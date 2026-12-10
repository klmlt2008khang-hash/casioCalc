# -*- coding: utf-8 -*-
# Casio FX-NVDA v3.2.5 Pro — Máy Tính Khoa Học, Toán Cao Cấp, Kinh Tế Vi Mô/Vĩ Mô & Xác Suất Thống Kê
# Thiết kế chuyên sâu cho sinh viên khối Kinh tế - Tài chính (Học viện Tài chính AOF):
# 1. Tính toán biểu thức khoa học, Phân số chính xác tuyệt đối (S<=>D), Lượng giác, Logarit, Tổ hợp C(n,k), Chỉnh hợp P(n,k), Tổng Sigma (sum), Gán biến nhớ.
# 2. Đại số tuyến tính (Ma trận): Nghịch đảo (inv), Định thức (det), Phụ hợp (adj), Hạng (rank),
#    Bậc thang rút gọn (rref), Chuyển vị (trans), Vết (trace), Trị riêng kèm độ bội (eigen),
#    Phân loại dạng toàn phương Sylvester (qform / sylvester), Nhân/Cộng/Trừ/Lũy thừa ma trận,
#    Giải hệ phương trình tuyến tính (linsolve), Mô hình Input-Output Leontief (leontief).
# 3. Giải tích & Tối ưu hóa (Toán Cao Cấp & Toán Kinh Tế):
#    - Đạo hàm công thức ký hiệu bằng AST (đa thức, phân thức, mũ, logarit, lượng giác, căn thức) + Đạo hàm cấp 1..6 tại điểm x0 chính xác.
#    - Đạo hàm riêng cấp 1, cấp 2, Gradient & Ma trận Hessian (pdiff, hessi), Hệ số co giãn (elasticity).
#    - Tích phân xác định & suy rộng (int) bằng nguyên hàm phân số + Gauss-Legendre thích nghi + khử kỳ dị bậc 7 tại cận.
#    - Giải phương trình 1 ẩn (solve) bằng phân tích nhân tử không bội (Square-Free GCD) + Định lý Rolle báo rõ nghiệm đơn/nghiệm kép/nghiệm bội.
#    - Tối ưu hóa hàm 1 biến (opt), GTLN/GTNN trên đoạn [a, b] (max, min).
#    - Cực trị tự do hàm 2 biến (opt2d) & Nhân tử Lagrange (lagrange) tự động nhận diện mọi cặp biến (x,y), (Q1,Q2), (K,L), (x1,x2).
# 4. Kinh tế vi mô, Kinh tế vĩ mô & Tài chính (Microeconomics, Macroeconomics & Finance):
#    - Cân bằng thị trường Cung - Cầu, Co giãn, Thặng dư CS/PS, Phúc lợi xã hội, Gánh nặng thuế & Tổn thất vô ích DWL (market).
#    - Tối ưu hóa lợi nhuận doanh nghiệp (MR=MC), Doanh thu cực đại, Ngưỡng hòa vốn AC_min, Điểm đóng cửa AVC_min & Chỉ số Lerner (firm).
#    - Giải hệ cân bằng vĩ mô IS-LM, AS-AD, Keynes (macro / islm), Bộ số nhân (mult), Số nhân tiền tệ (mmult), NPV (npv), IRR (irr), CAGR (growth).
# 5. Xác suất & Thống kê toán (Probability & Mathematical Statistics):
#    - Công thức Xác suất đầy đủ & Định lý Bayes (bayes), Biến ngẫu nhiên rời rạc E(X), V(X), Mod(X) (rv).
#    - Phân phối Nhị thức (binom), Poisson (poisson), Siêu bội (hyper), Chuẩn (normpdf, normcdf, norminv, normprob),
#      Hàm tích phân Laplace Phi_0(z) (laplace, laplaceinv), Phân vị Student t (tcdf, tinv), Chi-bình phương (chi2cdf, chi2inv), Fisher F (fcdf, finv).
#    - Thống kê mẫu đơn, Bảng tần số & Bảng ghép lớp (stat), Hồi quy & Tương quan tuyến tính (reg).
#    - Ước lượng khoảng tin cậy (ci_mean, ci_prop, ci_var), Tìm cỡ mẫu tối thiểu (comau_tb, comau_tyle),
#      Kiểm định giả thuyết 1 mẫu / 2 mẫu kèm P-value chính xác (test_mean, test_prop, test_var, test_2mean, test_2prop, test_2var).

from __future__ import annotations

import ast
import ctypes
from ctypes import byref, c_int, c_size_t, c_uint, c_ushort, sizeof
from fractions import Fraction
import cmath
import math
import os
import re
from typing import Callable

try:
	import addonHandler
	import api
	import config
	import controlTypes
	import globalPluginHandler
	import gui
	from gui import guiHelper
	from scriptHandler import getLastScriptRepeatCount, script
	import textInfos
	import tones
	import ui
	import wx

	addonHandler.initTranslation()
except ImportError:
	globalPluginHandler = None
	controlTypes = None
	wx = None

	def _(text: str) -> str:
		return text

	def getLastScriptRepeatCount() -> int:
		return 0


# ---------------------------------------------------------------------------
# 1. Xử lý phím Alt an toàn & Tự động dán kết quả (Chặn nhảy thanh Menu)
# ---------------------------------------------------------------------------
ULONG_PTR = c_size_t


class _MOUSEINPUT(ctypes.Structure):
	_fields_ = [
		("dx", c_int),
		("dy", c_int),
		("mouseData", c_uint),
		("dwFlags", c_uint),
		("time", c_uint),
		("dwExtraInfo", ULONG_PTR),
	]


class _KEYBDINPUT(ctypes.Structure):
	_fields_ = [
		("wVk", c_ushort),
		("wScan", c_ushort),
		("dwFlags", c_uint),
		("time", c_uint),
		("dwExtraInfo", ULONG_PTR),
	]


class _HARDWAREINPUT(ctypes.Structure):
	_fields_ = [
		("uMsg", c_uint),
		("wParamL", c_ushort),
		("wParamH", c_ushort),
	]


class _INPUT_UNION(ctypes.Union):
	_fields_ = [
		("mi", _MOUSEINPUT),
		("ki", _KEYBDINPUT),
		("hi", _HARDWAREINPUT),
	]


class _INPUT(ctypes.Structure):
	_fields_ = [
		("type", c_uint),
		("u", _INPUT_UNION),
	]


def _send_vk_tap(vk_code: int) -> None:
	if os.name != "nt" or not hasattr(ctypes, "windll"):
		return
	try:
		user32 = ctypes.windll.user32
		KEYEVENTF_KEYUP = 0x0002
		inputs = (_INPUT * 2)()
		inputs[0].type = 1
		inputs[0].u.ki.wVk = vk_code
		inputs[0].u.ki.dwFlags = 0
		inputs[1].type = 1
		inputs[1].u.ki.wVk = vk_code
		inputs[1].u.ki.dwFlags = KEYEVENTF_KEYUP
		user32.SendInput(2, byref(inputs), sizeof(_INPUT))
	except Exception:
		pass


def _send_ctrl_v() -> None:
	if os.name != "nt" or not hasattr(ctypes, "windll"):
		return
	try:
		user32 = ctypes.windll.user32
		KEYEVENTF_KEYUP = 0x0002
		VK_MENU = 0x12
		VK_LMENU = 0xA4
		VK_RMENU = 0xA5
		VK_CONTROL = 0x11
		VK_V = 0x56
		# Nhả ảo phím Alt trước khi bắn Ctrl+V để tránh bị ứng dụng nhận thành Ctrl+Alt+V (Paste Special)
		seq = (
			(VK_LMENU, KEYEVENTF_KEYUP),
			(VK_RMENU, KEYEVENTF_KEYUP),
			(VK_MENU, KEYEVENTF_KEYUP),
			(VK_CONTROL, 0),
			(VK_V, 0),
			(VK_V, KEYEVENTF_KEYUP),
			(VK_CONTROL, KEYEVENTF_KEYUP),
		)
		inputs = (_INPUT * len(seq))()
		for idx, (vk, flags) in enumerate(seq):
			inputs[idx].type = 1
			inputs[idx].u.ki.wVk = vk
			inputs[idx].u.ki.dwFlags = flags
		user32.SendInput(len(seq), byref(inputs), sizeof(_INPUT))
	except Exception:
		pass


def _suppress_alt_menu_activation() -> None:
	if os.name != "nt" or not hasattr(ctypes, "windll"):
		return
	try:
		_send_vk_tap(0xE8)
	except Exception:
		pass


def _copy_to_clipboard(text: str) -> None:
	if not text:
		return
	try:
		api.copyToClip(text)
	except Exception:
		pass


# ---------------------------------------------------------------------------
# 2. Định dạng Số học, Phân số Tối giản (S<=>D) & Đọc Tiếng Việt Tự Nhiên
# ---------------------------------------------------------------------------
def _to_exact_fraction(val: float, max_denominator: int = 10000) -> Fraction | None:
	if not math.isfinite(val):
		return None
	try:
		fr = Fraction(val).limit_denominator(max_denominator)
		if abs(float(fr) - val) <= 1e-9:
			return fr
	except Exception:
		pass
	return None


def _format_number(val: float | Fraction, prefer_fraction: bool = True) -> str:
	if isinstance(val, Fraction):
		if val.denominator == 1:
			return str(val.numerator)
		if prefer_fraction and abs(val.denominator) <= 10000:
			dec = float(val)
			return f"{val.numerator}/{val.denominator} (≈ {dec:.6g})"
		return f"{float(val):.6g}"

	if not math.isfinite(val):
		if math.isnan(val):
			return "Không xác định (NaN)"
		return "+∞" if val > 0 else "-∞"

	if abs(val) < 1e-12:
		val = 0.0

	if abs(val - round(val)) <= 1e-9:
		return str(int(round(val)))

	if prefer_fraction:
		fr = _to_exact_fraction(val)
		if fr is not None and fr.denominator != 1 and abs(fr.denominator) <= 1000:
			return f"{fr.numerator}/{fr.denominator} (≈ {val:.6g})"

		pi_ratio = val / math.pi
		fr_pi = _to_exact_fraction(pi_ratio, max_denominator=120)
		if fr_pi is not None and fr_pi != 0 and abs(fr_pi.denominator) <= 24:
			if fr_pi.denominator == 1:
				coef = "" if fr_pi.numerator == 1 else ("-" if fr_pi.numerator == -1 else f"{fr_pi.numerator}*")
				return f"{coef}pi (≈ {val:.6g})"
			return f"({fr_pi.numerator}/{fr_pi.denominator})*pi (≈ {val:.6g})"

	return f"{val:.8g}"


def _format_fraction_cell(fr: Fraction | None, prefer_fraction: bool = True) -> str:
	if fr is None:
		return "0"
	if fr.denominator == 1:
		return str(fr.numerator)
	if prefer_fraction and abs(fr.denominator) <= 10000:
		return f"{fr.numerator}/{fr.denominator}"
	return f"{float(fr):.6g}"


# ---------------------------------------------------------------------------
# 3. Bộ Giải Đa Thức Hữu Tỉ Chính Xác Tuyệt Đối (Square-Free GCD & Rolle)
# ---------------------------------------------------------------------------
def _poly_trim(coeffs: list[Fraction]) -> list[Fraction]:
	res = list(coeffs)
	while len(res) > 1 and res[-1] == 0:
		res.pop()
	return res if res else [Fraction(0)]


def _poly_deg(coeffs: list[Fraction]) -> int:
	c = _poly_trim(coeffs)
	if len(c) == 1 and c[0] == 0:
		return -1
	return len(c) - 1


def _poly_monic(coeffs: list[Fraction]) -> list[Fraction]:
	c = _poly_trim(coeffs)
	if not c or c[-1] == 0:
		return [Fraction(0)]
	lead = c[-1]
	return [x / lead for x in c]


def _poly_divmod(u: list[Fraction], v: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
	u = _poly_trim(u)
	v = _poly_trim(v)
	du = _poly_deg(u)
	dv = _poly_deg(v)
	if dv < 0:
		raise ZeroDivisionError("Chia đa thức cho 0.")
	if du < dv:
		return [Fraction(0)], u
	rem = list(u)
	quot = [Fraction(0)] * (du - dv + 1)
	lead_v = v[-1]
	for k in range(du - dv, -1, -1):
		if len(rem) - 1 < k + dv:
			continue
		coef = rem[k + dv] / lead_v
		quot[k] = coef
		if coef != 0:
			for j in range(dv + 1):
				rem[k + j] -= coef * v[j]
		rem = _poly_trim(rem)
	return _poly_trim(quot), _poly_trim(rem)


def _poly_gcd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
	a = _poly_trim(a)
	b = _poly_trim(b)
	while _poly_deg(b) > 0 or b[0] != 0:
		_, r = _poly_divmod(a, b)
		a, b = b, r
	return _poly_monic(a)


def _poly_deriv_list(coeffs: list[Fraction]) -> list[Fraction]:
	if len(coeffs) <= 1:
		return [Fraction(0)]
	return _poly_trim([coeffs[k] * k for k in range(1, len(coeffs))])


def _poly_eval_float(coeffs: list[float], x: float) -> float:
	acc = 0.0
	for c in reversed(coeffs):
		acc = acc * x + c
	return acc


def _solve_squarefree_poly_real_roots(coeffs: list[Fraction]) -> list[float]:
	coeffs = _poly_monic(coeffs)
	deg = _poly_deg(coeffs)
	if deg <= 0:
		return []
	if deg == 1:
		return [float(-coeffs[0] / coeffs[1])]
	if deg == 2:
		a, b, c = float(coeffs[2]), float(coeffs[1]), float(coeffs[0])
		disc = b * b - 4.0 * a * c
		if disc < -1e-14:
			return []
		if disc <= 1e-14:
			return [-b / (2.0 * a)]
		sq = math.sqrt(disc)
		r1 = (-b - sq) / (2.0 * a)
		r2 = (-b + sq) / (2.0 * a)
		return sorted([r1, r2])

	d_coeffs = _poly_deriv_list(coeffs)
	crit_pts = _solve_poly_all_real_roots(d_coeffs)
	crit_xs = [r for r, _ in crit_pts]

	f_coeffs = [float(c) for c in coeffs]
	df_coeffs = [float(c) for c in d_coeffs]
	bound = 1.0 + max(abs(f_coeffs[k]) for k in range(deg))
	pts = [-bound] + [x for x in crit_xs if -bound < x < bound] + [bound]

	roots: list[float] = []
	for i in range(len(pts) - 1):
		a, b = pts[i], pts[i + 1]
		fa = _poly_eval_float(f_coeffs, a)
		fb = _poly_eval_float(f_coeffs, b)
		if abs(fa) <= 1e-13:
			roots.append(a)
			continue
		if abs(fb) <= 1e-13:
			continue
		if fa * fb < 0:
			lo, hi = a, b
			flo, _ = fa, fb
			cur = 0.5 * (lo + hi)
			for _ in range(80):
				fc = _poly_eval_float(f_coeffs, cur)
				if abs(fc) <= 1e-14 or abs(hi - lo) <= 1e-14 * max(1.0, abs(cur)):
					break
				if flo * fc <= 0:
					hi = cur
				else:
					lo, flo = cur, fc
				dfc = _poly_eval_float(df_coeffs, cur)
				if abs(dfc) > 1e-12:
					nxt = cur - fc / dfc
					if lo < nxt < hi:
						cur = nxt
						continue
				cur = 0.5 * (lo + hi)
			roots.append(cur)
	if abs(_poly_eval_float(f_coeffs, pts[-1])) <= 1e-13:
		roots.append(pts[-1])

	cleaned: list[float] = []
	for r in sorted(roots):
		if abs(r) < 1e-12:
			r = 0.0
		elif abs(r - round(r)) <= 1e-9:
			if abs(_poly_eval_float(f_coeffs, float(round(r)))) <= abs(_poly_eval_float(f_coeffs, r)) + 1e-12:
				r = float(round(r))
		if not cleaned or abs(cleaned[-1] - r) > 1e-7 * max(1.0, abs(r)):
			cleaned.append(r)
	return cleaned


def _solve_poly_all_real_roots(coeffs: list[Fraction]) -> list[tuple[float, int]]:
	coeffs = _poly_trim(coeffs)
	deg = _poly_deg(coeffs)
	if deg <= 0:
		return []
	rem_p = _poly_monic(coeffs)
	root_mult: dict[float, int] = {}
	while _poly_deg(rem_p) > 0:
		dp = _poly_deriv_list(rem_p)
		g = _poly_gcd(rem_p, dp)
		sq_free, _ = _poly_divmod(rem_p, g)
		simple_roots = _solve_squarefree_poly_real_roots(sq_free)
		for r in simple_roots:
			matched = None
			for k in root_mult:
				if abs(k - r) <= 1e-6 * max(1.0, abs(r)):
					matched = k
					break
			if matched is not None:
				root_mult[matched] += 1
			else:
				root_mult[r] = 1
		rem_p = g
	return sorted(root_mult.items(), key=lambda item: item[0])


# ---------------------------------------------------------------------------
# 4. Bộ Giải Đại Số Tuyến Tính, Ma Trận, Sylvester & Mô Hình Leontief
# ---------------------------------------------------------------------------
def _parse_number_or_fraction(token: str, ans_val: float = 0.0) -> Fraction:
	t = token.strip()
	if not t:
		raise ValueError("Phần tử ma trận rỗng.")
	if t.lower() == "ans":
		return Fraction(ans_val).limit_denominator(100000)
	if "/" in t and not any(op in t for op in ("+", "*", "^", "(")):
		parts = t.split("/", 1)
		return Fraction(int(parts[0].strip()), int(parts[1].strip()))
	try:
		return Fraction(t).limit_denominator(100000)
	except Exception:
		val = _safe_eval_expr(t, {"x": 0.0, "Ans": ans_val, "ans": ans_val})
		return Fraction(val).limit_denominator(100000)


def _parse_matrix(raw_str: str, ans_val: float = 0.0) -> list[list[Fraction]]:
	s = raw_str.strip()
	if not s:
		raise ValueError("Chưa nhập dữ liệu ma trận.")

	if s.startswith("[") and s.endswith("]"):
		inner = s[1:-1].strip()
		inner = re.sub(r"\]\s*,\s*\[", ";", inner)
		inner = inner.replace("[", "").replace("]", "")
		s = inner

	row_strs = [r.strip() for r in re.split(r"[;\r\n]+", s) if r.strip()]
	if not row_strs:
		raise ValueError("Không nhận diện được các hàng của ma trận.")

	matrix: list[list[Fraction]] = []
	col_count: int | None = None
	for r_idx, r_str in enumerate(row_strs, start=1):
		if "," in r_str:
			tokens = [tok.strip() for tok in r_str.split(",") if tok.strip()]
		else:
			tokens = [tok.strip() for tok in r_str.split() if tok.strip()]
		if not tokens:
			continue
		row = [_parse_number_or_fraction(tok, ans_val=ans_val) for tok in tokens]
		if col_count is None:
			col_count = len(row)
		elif len(row) != col_count:
			raise ValueError(
				f"Hàng {r_idx} có {len(row)} phần tử, không khớp với hàng 1 có {col_count} phần tử."
			)
		matrix.append(row)

	if not matrix:
		raise ValueError("Ma trận rỗng.")
	return matrix


def _format_matrix_spoken_and_visual(
	mat: list[list[Fraction]],
	title: str = "Ma trận kết quả",
	prefer_fraction: bool = True,
) -> tuple[str, str]:
	m = len(mat)
	n = len(mat[0]) if m > 0 else 0
	visual_lines = [f"{title} (cấp {m}x{n}):"]
	spoken_rows: list[str] = []

	for i, row in enumerate(mat, start=1):
		cells = [_format_fraction_cell(c, prefer_fraction=prefer_fraction) for c in row]
		visual_lines.append("  [ " + "  ,  ".join(cells) + " ]")
		spoken_rows.append(f"Hàng {i}: " + ", ".join(cells))

	spoken = f"{title} cấp {m} nhân {n}. " + ". ".join(spoken_rows) + "."
	visual = "\n".join(visual_lines)
	return spoken, visual


def _matrix_determinant(mat: list[list[Fraction]]) -> Fraction:
	n = len(mat)
	if n == 0 or len(mat[0]) != n:
		raise ValueError(f"Định thức chỉ tính được cho ma trận vuông (hiện tại là {n}x{len(mat[0]) if n else 0}).")
	a = [[cell for cell in row] for row in mat]
	det = Fraction(1)
	sign = 1
	for i in range(n):
		pivot = i
		while pivot < n and a[pivot][i] == 0:
			pivot += 1
		if pivot == n:
			return Fraction(0)
		if pivot != i:
			a[i], a[pivot] = a[pivot], a[i]
			sign = -sign
		piv_val = a[i][i]
		det *= piv_val
		for r in range(i + 1, n):
			if a[r][i] != 0:
				factor = a[r][i] / piv_val
				for c in range(i, n):
					a[r][c] -= factor * a[i][c]
	return det * sign


def _matrix_inverse(mat: list[list[Fraction]]) -> list[list[Fraction]]:
	n = len(mat)
	if n == 0 or len(mat[0]) != n:
		raise ValueError(f"Ma trận nghịch đảo chỉ tồn tại cho ma trận vuông (hiện tại là {n}x{len(mat[0]) if n else 0}).")
	aug = [
		[mat[r][c] for c in range(n)] + [Fraction(1 if r == c else 0) for c in range(n)]
		for r in range(n)
	]
	for i in range(n):
		pivot = i
		while pivot < n and aug[pivot][i] == 0:
			pivot += 1
		if pivot == n:
			raise ValueError("Định thức det(A) = 0: Ma trận suy biến (không khả nghịch / không có ma trận nghịch đảo).")
		if pivot != i:
			aug[i], aug[pivot] = aug[pivot], aug[i]
		piv_val = aug[i][i]
		for c in range(2 * n):
			aug[i][c] /= piv_val
		for r in range(n):
			if r != i and aug[r][i] != 0:
				factor = aug[r][i]
				for c in range(2 * n):
					aug[r][c] -= factor * aug[i][c]
	return [row[n:] for row in aug]


def _matrix_adjugate(mat: list[list[Fraction]]) -> list[list[Fraction]]:
	n = len(mat)
	if n == 0 or len(mat[0]) != n:
		raise ValueError("Ma trận phụ hợp adj(A) chỉ xác định cho ma trận vuông.")
	if n == 1:
		return [[Fraction(1)]]
	adj = [[Fraction(0) for _ in range(n)] for _ in range(n)]
	for r in range(n):
		for c in range(n):
			minor = [
				[mat[i][j] for j in range(n) if j != c]
				for i in range(n) if i != r
			]
			sign = Fraction(1 if (r + c) % 2 == 0 else -1)
			adj[c][r] = sign * _matrix_determinant(minor)
	return adj


def _matrix_rref_and_rank(mat: list[list[Fraction]]) -> tuple[list[list[Fraction]], int, list[int]]:
	m = len(mat)
	n = len(mat[0]) if m > 0 else 0
	a = [[cell for cell in row] for row in mat]
	lead = 0
	pivot_cols: list[int] = []
	for r in range(m):
		if lead >= n:
			break
		i = r
		while a[i][lead] == 0:
			i += 1
			if i == m:
				i = r
				lead += 1
				if lead == n:
					return a, len(pivot_cols), pivot_cols
		a[i], a[r] = a[r], a[i]
		lv = a[r][lead]
		a[r] = [x / lv for x in a[r]]
		for i_row in range(m):
			if i_row != r:
				lv2 = a[i_row][lead]
				if lv2 != 0:
					a[i_row] = [iv - lv2 * rv for rv, iv in zip(a[r], a[i_row])]
		pivot_cols.append(lead)
		lead += 1
	return a, len(pivot_cols), pivot_cols


def _is_symmetric_matrix(mat: list[list[Fraction]]) -> bool:
	n = len(mat)
	for r in range(n):
		for c in range(r + 1, n):
			if mat[r][c] != mat[c][r]:
				return False
	return True


def _all_principal_minors_by_order(mat: list[list[Fraction]]) -> dict[int, list[Fraction]]:
	from itertools import combinations
	n = len(mat)
	by_order: dict[int, list[Fraction]] = {}
	for k in range(1, n + 1):
		minors_k: list[Fraction] = []
		for idxs in combinations(range(n), k):
			sub = [[mat[r][c] for c in idxs] for r in idxs]
			minors_k.append(_matrix_determinant(sub))
		by_order[k] = minors_k
	return by_order


def _sylvester_quadratic_form(mat: list[list[Fraction]], prefer_fraction: bool = True) -> tuple[str, str, str]:
	n = len(mat)
	if n == 0 or len(mat[0]) != n:
		raise ValueError("Tiêu chuẩn Sylvester chỉ áp dụng cho ma trận vuông.")

	is_sym = _is_symmetric_matrix(mat)
	if is_sym:
		sym_mat = mat
		sym_note_spoken = ""
		sym_note_visual = ""
	else:
		sym_mat = [
			[(mat[r][c] + mat[c][r]) / Fraction(2) for c in range(n)]
			for r in range(n)
		]
		sym_note_spoken = "Lưu ý: Ma trận đầu vào không đối xứng, đã đối xứng hóa A_s = (A + A^T)/2. "
		sym_note_visual = "  • Lưu ý: Ma trận A không đối xứng; dạng toàn phương x^T A x = x^T A_s x với A_s = (A + A^T)/2\n"

	minors: list[Fraction] = []
	for k in range(1, n + 1):
		sub = [row[:k] for row in sym_mat[:k]]
		minors.append(_matrix_determinant(sub))

	minor_strs = [f"Δ{k} = {_format_fraction_cell(m, prefer_fraction)}" for k, m in enumerate(minors, start=1)]
	pos_def = all(m > 0 for m in minors)
	neg_def = all((m < 0 if k % 2 == 1 else m > 0) for k, m in enumerate(minors, start=1))

	if pos_def:
		verdict = "XÁC ĐỊNH DƯƠNG (vì mọi Δ_k > 0)"
	elif neg_def:
		verdict = "XÁC ĐỊNH ÂM (vì Δ_1 < 0, Δ_2 > 0, ... đan dấu)"
	elif n <= 6:
		# Kiểm tra chính xác tất cả định thức con chính (mọi cấp k = 1..n) để phân biệt PSD, NSD và Không xác định dấu
		all_pm = _all_principal_minors_by_order(sym_mat)
		is_zero_mat = all(sym_mat[r][c] == 0 for r in range(n) for c in range(n))
		is_psd = all(m >= 0 for k in range(1, n + 1) for m in all_pm[k])
		is_nsd = all((m <= 0 if k % 2 == 1 else m >= 0) for k in range(1, n + 1) for m in all_pm[k])
		if is_zero_mat:
			verdict = "DẠNG TOÀN PHƯƠNG KHÔNG (đồng nhất bằng 0)"
		elif is_psd:
			verdict = "NỬA XÁC ĐỊNH DƯƠNG (mọi định thức con chính ≥ 0 và có ít nhất 1 định thức con chính = 0)"
		elif is_nsd:
			verdict = "NỬA XÁC ĐỊNH ÂM (mọi định thức con chính cấp k thỏa (-1)^k * M_k ≥ 0 và có suy biến)"
		else:
			verdict = "KHÔNG XÁC ĐỊNH DẤU (Đổi dấu)"
	else:
		if any(m == 0 for m in minors):
			verdict = "SUY BIẾN / CẦN KIỂM TRA THÊM (có định thức con chính bằng 0)"
		else:
			verdict = "KHÔNG XÁC ĐỊNH DẤU (Đổi dấu)"

	spoken = f"{sym_note_spoken}Định thức con chính Sylvester: {', '.join(minor_strs)}. Kết luận dạng toàn phương: {verdict}."
	visual = (
		f"Phân tích Dạng toàn phương theo Tiêu chuẩn Sylvester (cấp {n}x{n}):\n"
		+ sym_note_visual
		+ f"  • Các định thức con chính dẫn đầu: {', '.join(minor_strs)}\n"
		+ f"  • Kết luận: {verdict}"
	)
	clip = ", ".join(_format_fraction_cell(m, prefer_fraction) for m in minors)
	return spoken, visual, clip


def _matrix_eigenvalues(mat: list[list[Fraction]], prefer_fraction: bool = True) -> tuple[str, str, str]:
	n = len(mat)
	if n == 0 or len(mat[0]) != n:
		raise ValueError("Giá trị riêng chỉ tính cho ma trận vuông.")
	is_sym = _is_symmetric_matrix(mat)
	sp_syl, vis_syl = "", ""
	if is_sym:
		sp_syl, vis_syl, _ = _sylvester_quadratic_form(mat, prefer_fraction=prefer_fraction)

	if n == 2:
		tr = mat[0][0] + mat[1][1]
		det = mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
		disc = float(tr * tr - 4 * det)
		poly = f"λ^2 - ({_format_fraction_cell(tr, prefer_fraction)})*λ + ({_format_fraction_cell(det, prefer_fraction)}) = 0"
		syl_tail = f" {sp_syl}" if is_sym else ""
		if disc >= -1e-12:
			d_sqrt = math.sqrt(max(0.0, disc))
			l1 = (float(tr) + d_sqrt) / 2.0
			l2 = (float(tr) - d_sqrt) / 2.0
			if abs(l1 - l2) <= 1e-9:
				l_s = _format_number(l1, prefer_fraction)
				spoken = f"Đa thức đặc trưng {poly}. Ma trận có 1 trị riêng kép λ = {l_s} (bội 2).{syl_tail}"
				clip = _format_number(l1, prefer_fraction=False)
			else:
				low_l, high_l = min(l1, l2), max(l1, l2)
				l1_s, l2_s = _format_number(low_l, prefer_fraction), _format_number(high_l, prefer_fraction)
				spoken = f"Đa thức đặc trưng {poly}. Hai giá trị riêng thực: λ1 = {l1_s}, λ2 = {l2_s}.{syl_tail}"
				clip = f"{_format_number(low_l, False)}, {_format_number(high_l, False)}"
		else:
			re_p = float(tr) / 2.0
			im_p = math.sqrt(-disc) / 2.0
			spoken = f"Đa thức đặc trưng {poly}. Hai giá trị riêng phức liên hợp: λ = {_format_number(re_p, prefer_fraction)} ± {_format_number(im_p, prefer_fraction)}i."
			clip = f"{_format_number(re_p, False)} ± {_format_number(im_p, False)}i"
		visual = f"{spoken}\n\n{vis_syl}" if is_sym else spoken
		return spoken, visual, clip

	if n == 3:
		tr = mat[0][0] + mat[1][1] + mat[2][2]
		m11 = mat[1][1] * mat[2][2] - mat[1][2] * mat[2][1]
		m22 = mat[0][0] * mat[2][2] - mat[0][2] * mat[2][0]
		m33 = mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
		c2 = m11 + m22 + m33
		det = _matrix_determinant(mat)
		# Đa thức đặc trưng: λ^3 - tr*λ^2 + c2*λ - det = 0
		roots_mult = _solve_poly_all_real_roots([-det, c2, -tr, Fraction(1)])
		r_parts: list[str] = []
		clip_parts: list[str] = []
		total_real_mult = sum(mult for _, mult in roots_mult)
		for idx, (r, mult) in enumerate(roots_mult, start=1):
			r_s = _format_number(r, prefer_fraction)
			mult_note = f" (bội {mult})" if mult > 1 else ""
			r_parts.append(f"λ{idx} = {r_s}{mult_note}")
			clip_parts.append(_format_number(r, prefer_fraction=False))

		complex_note = ""
		if total_real_mult == 1 and len(roots_mult) == 1:
			# Chia đa thức bậc 3 cho (λ - r1) để lấy 2 nghiệm phức liên hợp: λ^2 + b*λ + c = 0
			r1 = roots_mult[0][0]
			b_q = r1 - float(tr)
			c_q = float(c2) + r1 * b_q
			disc_q = b_q * b_q - 4.0 * c_q
			if disc_q < -1e-9:
				re_p = -b_q / 2.0
				im_p = math.sqrt(-disc_q) / 2.0
				complex_note = f"; Hai giá trị riêng phức liên hợp: λ2,3 = {_format_number(re_p, prefer_fraction)} ± {_format_number(im_p, prefer_fraction)}i"
				clip_parts.append(f"{_format_number(re_p, False)} ± {_format_number(im_p, False)}i")

		r_str = ", ".join(r_parts) if r_parts else "Không có trị riêng thực"
		syl_tail = f" {sp_syl}" if is_sym else ""
		spoken = (
			f"Vết trace(A) = {_format_number(tr, prefer_fraction)}, Định thức det(A) = {_format_number(det, prefer_fraction)}. "
			f"Đa thức đặc trưng: λ^3 - ({_format_fraction_cell(tr, prefer_fraction)})*λ^2 + ({_format_fraction_cell(c2, prefer_fraction)})*λ - ({_format_fraction_cell(det, prefer_fraction)}) = 0. "
			f"Giá trị riêng thực: {r_str}{complex_note}.{syl_tail}"
		)
		visual = f"{spoken}\n\n{vis_syl}" if is_sym else spoken
		return spoken, visual, ", ".join(clip_parts)

	# Ma trận vuông cấp n >= 4: Thuật toán Faddeev-LeVerrier trên phân số Fraction chính xác
	# det(λI - A) = λ^n - p_1*λ^(n-1) - p_2*λ^(n-2) - ... - p_n = 0
	b_mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
	p_coeffs: list[Fraction] = []
	for k in range(1, n + 1):
		if k == 1:
			b_mat = [row[:] for row in mat]
		else:
			prev_p = p_coeffs[-1]
			shifted = [
				[b_mat[r][c] - (prev_p if r == c else Fraction(0)) for c in range(n)]
				for r in range(n)
			]
			b_mat = [
				[sum((mat[r][m] * shifted[m][c] for m in range(n)), Fraction(0)) for c in range(n)]
				for r in range(n)
			]
		pk = sum((b_mat[i][i] for i in range(n)), Fraction(0)) / Fraction(k)
		p_coeffs.append(pk)

	# Hệ số đa thức đặc trưng theo bậc tăng dần từ bậc 0 đến bậc n:
	# λ^n - p_1*λ^(n-1) - ... - p_n = 0
	char_poly: list[Fraction] = [-p_coeffs[n - 1 - deg] for deg in range(n)] + [Fraction(1)]
	tr = p_coeffs[0]
	det = ((-1) ** (n + 1)) * p_coeffs[-1]
	roots_mult = _solve_poly_all_real_roots(char_poly)
	r_parts_n: list[str] = []
	clip_parts_n: list[str] = []
	for idx, (r, mult) in enumerate(roots_mult, start=1):
		r_s = _format_number(r, prefer_fraction)
		mult_note = f" (bội {mult})" if mult > 1 else ""
		r_parts_n.append(f"λ{idx} = {r_s}{mult_note}")
		clip_parts_n.append(_format_number(r, prefer_fraction=False))
	r_str_n = ", ".join(r_parts_n) if r_parts_n else "Không có trị riêng thực"
	poly_str_n = _format_poly_coeffs(char_poly, "λ") + " = 0"
	syl_tail = f" {sp_syl}" if is_sym else ""
	spoken = (
		f"Ma trận cấp {n}x{n}: Vết trace(A) = {_format_number(tr, prefer_fraction)}, Định thức det(A) = {_format_number(det, prefer_fraction)}. "
		f"Đa thức đặc trưng: {poly_str_n}. Giá trị riêng thực: {r_str_n}.{syl_tail}"
	)
	visual = f"{spoken}\n\n{vis_syl}" if is_sym else spoken
	return spoken, visual, ", ".join(clip_parts_n)


def _solve_linear_system(aug_mat: list[list[Fraction]], var_names: list[str] | None = None, prefer_fraction: bool = True) -> tuple[str, str, str]:
	m = len(aug_mat)
	total_cols = len(aug_mat[0]) if m > 0 else 0
	if total_cols < 2:
		raise ValueError("Ma trận mở rộng của hệ phương trình phải có ít nhất 2 cột (các cột hệ số ẩn và cột hệ số tự do b ở cuối).")
	n_vars = total_cols - 1
	coeff_mat = [row[:n_vars] for row in aug_mat]

	rref_aug, rank_aug, _ = _matrix_rref_and_rank(aug_mat)
	_, rank_coeff, piv_coeff = _matrix_rref_and_rank(coeff_mat)

	if var_names is None or len(var_names) != n_vars:
		var_names = ["x", "y", "z", "t", "u", "v"] if n_vars <= 4 else [f"x{i+1}" for i in range(n_vars)]

	if rank_coeff < rank_aug:
		msg = f"Hệ phương trình VÔ NGHIỆM vì hạng ma trận hệ số r(A) = {rank_coeff} khác hạng ma trận mở rộng r(A|b) = {rank_aug}."
		return msg, msg, ""

	if rank_coeff == n_vars:
		sol_parts: list[str] = []
		clip_parts: list[str] = []
		for i in range(n_vars):
			val = rref_aug[i][n_vars]
			sol_parts.append(f"{var_names[i]} = {_format_number(val, prefer_fraction=prefer_fraction)}")
			clip_parts.append(f"{var_names[i]} = {_format_fraction_cell(val, prefer_fraction=prefer_fraction)}")
		spoken = "Hệ có nghiệm duy nhất: " + ", ".join(sol_parts) + "."
		visual = "Hệ phương trình có NGHIỆM DUY NHẤT (r(A) = r(A|b) = " + str(n_vars) + "):\n  " + "\n  ".join(sol_parts)
		return spoken, visual, ", ".join(clip_parts)

	free_cols = [c for c in range(n_vars) if c not in piv_coeff]
	free_names = [var_names[c] for c in free_cols]
	expr_lines: list[str] = []
	for row_idx, p_col in enumerate(piv_coeff):
		const_val = rref_aug[row_idx][n_vars]
		terms: list[str] = []
		if const_val != 0:
			terms.append(_format_fraction_cell(const_val, prefer_fraction=prefer_fraction))
		for f_col in free_cols:
			coef = -rref_aug[row_idx][f_col]
			if coef != 0:
				c_str = _format_fraction_cell(abs(coef), prefer_fraction=prefer_fraction)
				sign_str = "+" if coef > 0 else "-"
				if c_str == "1":
					terms.append(f"{sign_str} {var_names[f_col]}")
				else:
					terms.append(f"{sign_str} {c_str}*{var_names[f_col]}")
		rhs = " ".join(terms).lstrip("+ ").strip() or "0"
		expr_lines.append(f"{var_names[p_col]} = {rhs}")

	spoken = (
		f"Hệ có VÔ SỐ NGHIỆM phụ thuộc {len(free_cols)} ẩn tự do ({', '.join(free_names)}) "
		f"vì r(A) = r(A|b) = {rank_coeff} < {n_vars}. Nghiệm tổng quát: " + "; ".join(expr_lines) + "."
	)
	visual = (
		f"Hệ phương trình có VÔ SỐ NGHIỆM (r(A) = r(A|b) = {rank_coeff} < {n_vars}):\n"
		f"  Ẩn tự do: {', '.join(free_names)} ∈ ℝ\n  " + "\n  ".join(expr_lines)
	)
	return spoken, visual, "; ".join(expr_lines)


def _solve_leontief_io(inner: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	if "|" in inner:
		left_s, right_s = inner.split("|", 1)
		mat_a = _parse_matrix(left_s, ans_val=ans_val)
		raw_d = [tok.strip() for tok in re.split(r"[,;\s\r\n]+", right_s.strip()) if tok.strip()]
		vec_d = [_parse_number_or_fraction(tok, ans_val=ans_val) for tok in raw_d]
	else:
		mat_a = _parse_matrix(inner, ans_val=ans_val)
		vec_d = None

	n = len(mat_a)
	if n == 0 or len(mat_a[0]) != n:
		raise ValueError(f"Ma trận hệ số chi phí trực tiếp A trong mô hình Leontief phải là ma trận vuông (hiện tại {n}x{len(mat_a[0]) if n else 0}).")

	i_minus_a = [
		[(Fraction(1) if r == c else Fraction(0)) - mat_a[r][c] for c in range(n)]
		for r in range(n)
	]
	det_ima = _matrix_determinant(i_minus_a)
	if det_ima == 0:
		raise ValueError("det(I - A) = 0: Mô hình Leontief suy biến, không tồn tại ma trận (I - A)^(-1).")

	inv_ima = _matrix_inverse(i_minus_a)
	# Kiểm tra điều kiện Hawkins-Simon (mọi định thức con chính dẫn đầu của I - A > 0 và mọi phần tử B >= 0)
	hs_minors_ok = all(_matrix_determinant([row[:k] for row in i_minus_a[:k]]) > 0 for k in range(1, n + 1))
	hs_nonneg_ok = all(inv_ima[r][c] >= 0 for r in range(n) for c in range(n))
	hs_ok = hs_minors_ok and hs_nonneg_ok
	hs_spoken = "" if hs_ok else " CẢNH BÁO: Ma trận A KHÔNG thỏa mãn điều kiện Hawkins-Simon (nền kinh tế không có khả năng sinh lời / tồn tại phần tử âm trong (I - A)^(-1))."
	hs_visual = "  • Điều kiện Hawkins-Simon: THỎA MÃN (nền kinh tế có khả năng sinh lời)\n" if hs_ok else "  • Điều kiện Hawkins-Simon: KHÔNG THỎA MÃN (Cảnh báo: không sinh lời / có hệ số âm)\n"

	sp_b, vis_b = _format_matrix_spoken_and_visual(
		inv_ima,
		title="Ma trận hệ số chi phí toàn bộ B = (I - A)^(-1)",
		prefer_fraction=prefer_fraction,
	)
	det_str = _format_number(det_ima, prefer_fraction=prefer_fraction)

	if vec_d is None:
		spoken = f"Mô hình Leontief cấp {n}: Định thức det(I - A) = {det_str}.{hs_spoken} {sp_b}"
		visual = f"Mô hình Input-Output Leontief (cấp {n}x{n}):\n  • det(I - A) = {det_str}\n{hs_visual}\n{vis_b}"
		clip_s = "; ".join(", ".join(_format_fraction_cell(c, prefer_fraction=prefer_fraction) for c in r) for r in inv_ima)
		return spoken, visual, clip_s

	if len(vec_d) != n:
		raise ValueError(f"Vectơ cầu cuối d có {len(vec_d)} phần tử, không khớp với số ngành n = {n} của ma trận A.")

	vec_x = [
		sum((inv_ima[r][c] * vec_d[c] for c in range(n)), Fraction(0))
		for r in range(n)
	]
	x_parts = [f"X{i+1} = {_format_number(val, prefer_fraction=prefer_fraction)}" for i, val in enumerate(vec_x)]
	x_clip = ", ".join(f"X{i+1}={_format_fraction_cell(val, prefer_fraction=prefer_fraction)}" for i, val in enumerate(vec_x))
	spoken = (
		f"Mô hình Leontief {n} ngành: det(I - A) = {det_str}.{hs_spoken} "
		f"Tổng sản lượng cần sản xuất: {', '.join(x_parts)}. {sp_b}"
	)
	visual = (
		f"Mô hình Input-Output Leontief ({n} ngành):\n"
		f"  • Định thức det(I - A) = {det_str}\n"
		+ hs_visual
		+ f"  • Vectơ cầu cuối d = ({', '.join(_format_fraction_cell(v, prefer_fraction) for v in vec_d)})\n"
		+ f"  • Tổng sản lượng X = (I - A)^(-1) * d:\n    " + "\n    ".join(x_parts) + f"\n\n{vis_b}"
	)
	return spoken, visual, x_clip


# ---------------------------------------------------------------------------
# 5. Các Hàm Toán Học Đặc Biệt & Phân Phối Xác Suất Thống Kê Độ Chính Xác Cao
# ---------------------------------------------------------------------------
def _comb(n: float, k: float) -> int:
	ni, ki = int(round(n)), int(round(k))
	if ki < 0 or ki > ni:
		return 0
	return math.comb(ni, ki)


def _perm(n: float, k: float) -> int:
	ni, ki = int(round(n)), int(round(k))
	if ki < 0 or ki > ni:
		return 0
	return math.perm(ni, ki)


def _fact(n: float) -> int:
	return math.factorial(int(round(n)))


def _root(n: float, x: float) -> float:
	if x < 0 and int(round(n)) % 2 == 1:
		return -((-x) ** (1.0 / n))
	return x ** (1.0 / n)


def _cot(x: float) -> float:
	return 1.0 / math.tan(x)


def _log_flex(x: float, base: float = math.e) -> float:
	return math.log(x, base)


def _norm_pdf(x: float, mu: float = 0.0, sigma: float = 1.0) -> float:
	if sigma <= 0:
		raise ValueError("Độ lệch chuẩn sigma phải dương (sigma > 0).")
	z = (x - mu) / sigma
	return math.exp(-0.5 * z * z) / (sigma * math.sqrt(2.0 * math.pi))


def _norm_cdf(x: float, mu: float = 0.0, sigma: float = 1.0) -> float:
	if sigma <= 0:
		raise ValueError("Độ lệch chuẩn sigma phải dương (sigma > 0).")
	z = (x - mu) / (sigma * math.sqrt(2.0))
	return 0.5 * (1.0 + math.erf(z))


def _norm_prob(a: float, b: float, mu: float = 0.0, sigma: float = 1.0) -> float:
	if a > b:
		a, b = b, a
	return _norm_cdf(b, mu, sigma) - _norm_cdf(a, mu, sigma)


def _laplace_phi0(z: float) -> float:
	return 0.5 * math.erf(z / math.sqrt(2.0))


def _norm_inv(p: float, mu: float = 0.0, sigma: float = 1.0) -> float:
	if sigma <= 0:
		raise ValueError("Độ lệch chuẩn sigma phải dương (sigma > 0).")
	if p <= 0.0 or p >= 1.0:
		raise ValueError("Xác suất p trong norminv(p) phải nằm trong khoảng (0, 1).")
	a = [-3.969683028665376e01, 2.209460984245205e02, -2.759285104469687e02, 1.383577518672690e02, -3.066479806614716e01, 2.506628277459239e00]
	b = [-5.447609879822406e01, 1.615858368580409e02, -1.556989798598866e02, 6.680131188771972e01, -1.328068155288572e01]
	c = [-7.784894002430293e-03, -3.223964580411365e-01, -2.400758277161838e00, -2.549732539343734e00, 4.374664141464968e00, 2.938163982698783e00]
	d = [7.784695709041462e-03, 3.224671290700398e-01, 2.445134137142996e00, 3.754408661907416e00]
	plow = 0.02425
	phigh = 1.0 - plow
	if p < plow:
		q = math.sqrt(-2.0 * math.log(p))
		z = (((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) / ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1.0)
	elif p <= phigh:
		q = p - 0.5
		r = q * q
		z = (((((a[0] * r + a[1]) * r + a[2]) * r + a[3]) * r + a[4]) * r + a[5]) * q / (((((b[0] * r + b[1]) * r + b[2]) * r + b[3]) * r + b[4]) * r + 1.0)
	else:
		q = math.sqrt(-2.0 * math.log(1.0 - p))
		z = -(((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) / ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1.0)
	err = _norm_cdf(z, 0.0, 1.0) - p
	pdf = _norm_pdf(z, 0.0, 1.0)
	if pdf > 0:
		z -= err / (pdf - 0.5 * z * err)
	return mu + sigma * z


def _laplace_inv(val: float) -> float:
	if val <= -0.5 or val >= 0.5:
		raise ValueError("Giá trị hàm Laplace Phi_0(z) phải nằm trong khoảng (-0.5, 0.5).")
	return _norm_inv(val + 0.5, 0.0, 1.0)


def _betacf(a: float, b: float, x: float) -> float:
	MAXIT = 200
	EPS = 3.0e-14
	FPMIN = 1.0e-300
	qab = a + b
	qap = a + 1.0
	qam = a - 1.0
	c = 1.0
	d = 1.0 - qab * x / qap
	if abs(d) < FPMIN:
		d = FPMIN
	d = 1.0 / d
	h = d
	for m in range(1, MAXIT + 1):
		m2 = 2 * m
		aa = m * (b - m) * x / ((qam + m2) * (a + m2))
		d = 1.0 + aa * d
		if abs(d) < FPMIN:
			d = FPMIN
		c = 1.0 + aa / c
		if abs(c) < FPMIN:
			c = FPMIN
		d = 1.0 / d
		h *= d * c
		aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
		d = 1.0 + aa * d
		if abs(d) < FPMIN:
			d = FPMIN
		c = 1.0 + aa / c
		if abs(c) < FPMIN:
			c = FPMIN
		d = 1.0 / d
		delt = d * c
		h *= delt
		if abs(delt - 1.0) < EPS:
			break
	return h


def _reg_inc_beta(a: float, b: float, x: float) -> float:
	if x <= 0.0:
		return 0.0
	if x >= 1.0:
		return 1.0
	ln_bt = (
		math.lgamma(a + b)
		- math.lgamma(a)
		- math.lgamma(b)
		+ a * math.log(x)
		+ b * math.log(1.0 - x)
	)
	bt = math.exp(ln_bt)
	if x < (a + 1.0) / (a + b + 2.0):
		return bt * _betacf(a, b, x) / a
	return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def _reg_gamma_p(a: float, x: float) -> float:
	if x <= 0.0:
		return 0.0
	if a <= 0.0:
		raise ValueError("Tham số bậc tự do phải dương.")
	if x < a + 1.0:
		ap = a
		delt = sum_v = 1.0 / a
		for _ in range(300):
			ap += 1.0
			delt *= x / ap
			sum_v += delt
			if abs(delt) < abs(sum_v) * 1.0e-14:
				break
		return sum_v * math.exp(-x + a * math.log(x) - math.lgamma(a))
	FPMIN = 1.0e-300
	b = x + 1.0 - a
	c = 1.0 / FPMIN
	d = 1.0 / b
	h = d
	for i in range(1, 300):
		an = -i * (i - a)
		b += 2.0
		d = an * d + b
		if abs(d) < FPMIN:
			d = FPMIN
		c = b + an / c
		if abs(c) < FPMIN:
			c = FPMIN
		d = 1.0 / d
		delt = d * c
		h *= delt
		if abs(delt - 1.0) < 1.0e-14:
			break
	q = math.exp(-x + a * math.log(x) - math.lgamma(a)) * h
	return max(0.0, min(1.0, 1.0 - q))


def _student_t_cdf(t_val: float, df: float) -> float:
	if df <= 0:
		raise ValueError("Bậc tự do df của phân phối Student phải dương.")
	x = df / (df + t_val * t_val)
	ib = 0.5 * _reg_inc_beta(0.5 * df, 0.5, x)
	return 1.0 - ib if t_val >= 0 else ib


def _student_t_inv_cdf(p: float, df: float) -> float:
	if df <= 0:
		raise ValueError("Bậc tự do df của phân phối Student phải dương.")
	if p <= 0.0 or p >= 1.0:
		raise ValueError("Xác suất p phải nằm trong khoảng (0, 1).")
	if abs(p - 0.5) <= 1e-15:
		return 0.0
	sign = 1.0 if p > 0.5 else -1.0
	target = p if p > 0.5 else 1.0 - p
	z = _norm_inv(target)
	g1 = (z**3 + z) / 4.0
	g2 = (5.0 * z**5 + 16.0 * z**3 + 3.0 * z) / 96.0
	t_guess = z + g1 / df + g2 / (df * df)
	low, high = 0.0, max(10.0, t_guess * 4.0 + 10.0)
	while _student_t_cdf(high, df) < target:
		high *= 2.0
	cur = min(max(t_guess, low), high)
	for _ in range(60):
		cdf_v = _student_t_cdf(cur, df)
		err = cdf_v - target
		if abs(err) <= 1e-12:
			break
		if err < 0:
			low = cur
		else:
			high = cur
		pdf_v = math.exp(
			math.lgamma(0.5 * (df + 1.0))
			- math.lgamma(0.5 * df)
			- 0.5 * math.log(df * math.pi)
			- 0.5 * (df + 1.0) * math.log(1.0 + (cur * cur) / df)
		)
		if pdf_v > 1e-14:
			nxt = cur - err / pdf_v
			if low < nxt < high:
				cur = nxt
				continue
		cur = 0.5 * (low + high)
	return sign * cur


def _chi2_cdf(x: float, df: float) -> float:
	if df <= 0:
		raise ValueError("Bậc tự do df của phân phối Chi-bình phương phải dương.")
	if x <= 0:
		return 0.0
	return _reg_gamma_p(0.5 * df, 0.5 * x)


def _chi2_inv_cdf(p: float, df: float) -> float:
	if df <= 0:
		raise ValueError("Bậc tự do df của phân phối Chi-bình phương phải dương.")
	if p <= 0.0 or p >= 1.0:
		raise ValueError("Xác suất p phải nằm trong khoảng (0, 1).")
	z = _norm_inv(p)
	wh = 1.0 - 2.0 / (9.0 * df) + z * math.sqrt(2.0 / (9.0 * df))
	guess = max(0.01, df * (max(0.05, wh) ** 3))
	low = 0.0
	high = max(df + 20.0, guess * 3.0)
	while _chi2_cdf(high, df) < p:
		high *= 2.0
	cur = min(max(guess, low + 1e-8), high)
	for _ in range(70):
		cdf_v = _chi2_cdf(cur, df)
		err = cdf_v - p
		if abs(err) <= 1e-12:
			break
		if err < 0:
			low = cur
		else:
			high = cur
		pdf_v = math.exp((0.5 * df - 1.0) * math.log(max(cur, 1e-30)) - 0.5 * cur - 0.5 * df * math.log(2.0) - math.lgamma(0.5 * df))
		if pdf_v > 1e-15:
			nxt = cur - err / pdf_v
			if low < nxt < high:
				cur = nxt
				continue
		cur = 0.5 * (low + high)
	return cur


def _fisher_f_cdf(x: float, df1: float, df2: float) -> float:
	if df1 <= 0 or df2 <= 0:
		raise ValueError("Bậc tự do df1, df2 của phân phối Fisher F phải dương.")
	if x <= 0:
		return 0.0
	u = (df1 * x) / (df1 * x + df2)
	return _reg_inc_beta(0.5 * df1, 0.5 * df2, u)


def _fisher_f_inv_cdf(p: float, df1: float, df2: float) -> float:
	if df1 <= 0 or df2 <= 0:
		raise ValueError("Bậc tự do df1, df2 của phân phối Fisher F phải dương.")
	if p <= 0.0 or p >= 1.0:
		raise ValueError("Xác suất p phải nằm trong khoảng (0, 1).")
	low = 0.0
	high = 10.0
	while _fisher_f_cdf(high, df1, df2) < p:
		high *= 2.5
	cur = 1.0
	for _ in range(80):
		cdf_v = _fisher_f_cdf(cur, df1, df2)
		err = cdf_v - p
		if abs(err) <= 1e-11 or abs(high - low) <= 1e-11:
			break
		if err < 0:
			low = cur
		else:
			high = cur
		cur = 0.5 * (low + high)
	return cur


def _binom_pmf(n: int, p: float, k: int) -> float:
	if n < 0 or not (0.0 <= p <= 1.0):
		raise ValueError("Tham số Nhị thức cần n >= 0 và 0 <= p <= 1.")
	if k < 0 or k > n:
		return 0.0
	if p == 0.0:
		return 1.0 if k == 0 else 0.0
	if p == 1.0:
		return 1.0 if k == n else 0.0
	ln_p = math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * math.log(p) + (n - k) * math.log(1.0 - p)
	return math.exp(ln_p)


def _binom_cdf_range(n: int, p: float, a: int, b: int) -> float:
	if a > b:
		a, b = b, a
	lo = max(0, a)
	hi = min(n, b)
	if lo > hi:
		return 0.0
	return sum(_binom_pmf(n, p, k) for k in range(lo, hi + 1))


def _poisson_pmf(lam: float, k: int) -> float:
	if lam <= 0:
		raise ValueError("Tham số lambda của phân phối Poisson phải dương (lambda > 0).")
	if k < 0:
		return 0.0
	return math.exp(-lam + k * math.log(lam) - math.lgamma(k + 1))


def _poisson_cdf_range(lam: float, a: int, b: int) -> float:
	if a > b:
		a, b = b, a
	lo = max(0, a)
	if b < lo:
		return 0.0
	return sum(_poisson_pmf(lam, k) for k in range(lo, b + 1))


def _hyper_pmf(big_n: int, big_k: int, n: int, k: int) -> float:
	if big_n <= 0 or big_k < 0 or big_k > big_n or n < 0 or n > big_n:
		raise ValueError("Tham số phân phối Siêu bội không hợp lệ (cần 0 <= K <= N và 0 <= n <= N).")
	if k < max(0, n - (big_n - big_k)) or k > min(n, big_k):
		return 0.0
	return (math.comb(big_k, k) * math.comb(big_n - big_k, n - k)) / math.comb(big_n, n)


def _npv(rate: float, *cashflows: float) -> float:
	r = rate / 100.0 if abs(rate) >= 1.0 else rate
	total = 0.0
	for t, cf in enumerate(cashflows):
		total += cf / ((1.0 + r) ** t)
	return total


def _irr(*cashflows: float) -> float:
	if len(cashflows) < 2:
		raise ValueError("Hàm irr(CF0, CF1, ...) cần ít nhất 2 dòng tiền.")
	if not (any(c < 0 for c in cashflows) and any(c > 0 for c in cashflows)):
		raise ValueError("Dòng tiền tính IRR phải có ít nhất 1 dòng tiền âm (vốn đầu tư) và 1 dòng tiền dương.")

	def f_npv(r: float) -> float:
		return sum(cf / ((1.0 + r) ** t) for t, cf in enumerate(cashflows))

	roots = _find_real_roots(f_npv, low=-0.95, high=10.0, steps=2500)
	if not roots:
		raise ValueError("Không tìm thấy nghiệm IRR thực trong khoảng (-95%, 1000%).")
	best_r = min(roots, key=lambda r: abs(r - 0.1))
	return best_r * 100.0


# ---------------------------------------------------------------------------
# 6. Bộ Tiền Xử Lý, Đánh Giá Biểu Thức & Đạo Hàm Ký Hiệu AST Chính Xác
# ---------------------------------------------------------------------------
_USER_VARIABLES: dict[str, float] = {
	"M": 0.0,
}

_SAFE_MATH_ENV: dict[str, object] = {
	"__builtins__": {},
	"pi": math.pi,
	"PI": math.pi,
	"e": math.e,
	"E": math.e,
	"inf": float("inf"),
	"INF": float("inf"),
	"oo": float("inf"),
	"OO": float("inf"),
	"abs": abs,
	"round": round,
	"min": min,
	"max": max,
	"sqrt": math.sqrt,
	"cbrt": lambda x: _root(3, x),
	"root": _root,
	"exp": math.exp,
	"ln": math.log,
	"log": _log_flex,
	"log10": math.log10,
	"log2": math.log2,
	"sin": math.sin,
	"cos": math.cos,
	"tan": math.tan,
	"cot": _cot,
	"asin": math.asin,
	"acos": math.acos,
	"atan": math.atan,
	"sind": lambda d: math.sin(math.radians(d)),
	"cosd": lambda d: math.cos(math.radians(d)),
	"tand": lambda d: math.tan(math.radians(d)),
	"cotd": lambda d: _cot(math.radians(d)),
	"sinh": math.sinh,
	"cosh": math.cosh,
	"tanh": math.tanh,
	"deg": math.degrees,
	"rad": math.radians,
	"fact": _fact,
	"factorial": _fact,
	"C": _comb,
	"nCr": _comb,
	"comb": _comb,
	"P": _perm,
	"nPr": _perm,
	"perm": _perm,
	"gcd": lambda *args: math.gcd(*(int(round(x)) for x in args)),
	"lcm": lambda *args: math.lcm(*(int(round(x)) for x in args)),
	"normpdf": _norm_pdf,
	"normcdf": _norm_cdf,
	"norminv": _norm_inv,
	"normprob": _norm_prob,
	"phi": lambda z: _norm_cdf(z, 0.0, 1.0),
	"phi0": _laplace_phi0,
	"laplace": _laplace_phi0,
	"laplaceinv": _laplace_inv,
	"tcdf": _student_t_cdf,
	"tinv": lambda alpha, df: abs(_student_t_inv_cdf(1.0 - (alpha if alpha < 0.5 else (1.0 - alpha)), df)),
	"chi2cdf": _chi2_cdf,
	"chi2inv": lambda alpha, df: _chi2_inv_cdf(1.0 - alpha, df),
	"fcdf": _fisher_f_cdf,
	"finv": lambda alpha, df1, df2: _fisher_f_inv_cdf(1.0 - alpha, df1, df2),
	"binompdf": lambda n, p, k: _binom_pmf(int(round(n)), float(p), int(round(k))),
	"binomcdf": lambda n, p, k, b=None: (
		_binom_cdf_range(int(round(n)), float(p), 0, int(round(k)))
		if b is None
		else _binom_cdf_range(int(round(n)), float(p), int(round(k)), int(round(b)))
	),
	"poisspdf": lambda lam, k: _poisson_pmf(float(lam), int(round(k))),
	"poisscdf": lambda lam, k, b=None: (
		_poisson_cdf_range(float(lam), 0, int(round(k)))
		if b is None
		else _poisson_cdf_range(float(lam), int(round(k)), int(round(b)))
	),
	"hyperpdf": lambda big_n, big_k, n, k: _hyper_pmf(int(round(big_n)), int(round(big_k)), int(round(n)), int(round(k))),
	"npv": _npv,
	"irr": _irr,
}

_ALWAYS_CONST_NAMES = (set(_SAFE_MATH_ENV.keys()) | {"Ans", "ans", "__builtins__"}) - {"P", "C", "E"}


def _preprocess_math_expr(expr: str) -> str:
	s = expr.strip()
	s = s.replace("×", "*").replace("÷", "/").replace("−", "-").replace("–", "-")
	s = s.replace("^", "**")
	s = re.sub(r"\blog_(\d+(?:\.\d+)?)\s*\(([^()]+)\)", r"log((\2), \1)", s)
	s = re.sub(r"(\d+)\s*!", r"fact(\1)", s)
	s = re.sub(r"\bxy\b", "(x*y)", s)
	s = re.sub(r"\byx\b", "(y*x)", s)
	# Chỉ thêm dấu nhân sau số thực khi trước chữ số đầu tiên KHÔNG phải chữ cái, dấu gạch dưới hoặc chữ số/dấu chấm (tránh cắt đôi log10, log2, chi2inv, phi0, Q1, Q2)
	s = re.sub(r"(?<![a-zA-Z_\d\.])(\d+(?:\.\d+)?)\s*(?![eE][+-]?\d)([a-zA-Z\(])", r"\1*\2", s)
	# Giữa dấu đóng ngoặc ')' và số/chữ/mở ngoặc '('
	s = re.sub(r"(\))\s*(\d|[a-zA-Z\(])", r"\1*\2", s)
	# Giữa các biến toán học/kinh tế đơn lẻ và dấu mở ngoặc '(' (không áp dụng cho P(n,k) hay C(n,k))
	s = re.sub(r"\b(x|y|z|t|k|l|q|Q|Y|r|q1|q2|Q1|Q2|x1|x2|K|L|pi|e|Ans|ans)\s*(\()", r"\1*\2", s)
	return s


_ALLOWED_MATH_AST_NODES = (
	ast.Expression,
	ast.BinOp,
	ast.UnaryOp,
	ast.Call,
	ast.Name,
	ast.Load,
	ast.Constant,
	ast.Add,
	ast.Sub,
	ast.Mult,
	ast.Div,
	ast.FloorDiv,
	ast.Mod,
	ast.Pow,
	ast.UAdd,
	ast.USub,
)


def _validate_safe_math_ast(prep: str) -> None:
	if "__" in prep:
		raise ValueError("Biểu thức chứa cú pháp không hợp lệ.")
	tree = ast.parse(prep, mode="eval")
	for node in ast.walk(tree):
		if not isinstance(node, _ALLOWED_MATH_AST_NODES):
			raise ValueError(f"Cú pháp không được phép trong biểu thức toán học: {type(node).__name__}")
		if isinstance(node, ast.Call) and not isinstance(node.func, ast.Name):
			raise ValueError("Chỉ cho phép gọi hàm toán học hợp lệ.")


def _safe_eval_expr(expr: str, local_vars: dict[str, float] | None = None) -> float:
	prep = _preprocess_math_expr(expr)
	_validate_safe_math_ast(prep)
	env = dict(_SAFE_MATH_ENV)
	env.update(_USER_VARIABLES)
	if local_vars:
		env.update(local_vars)
	val = eval(prep, env, {})
	return float(val)


# --- BỘ XỬ LÝ ĐA THỨC & ĐẠO HÀM KÝ HIỆU BẰNG AST ---
class _SymbolicPolyError(Exception):
	pass


class _SymbolicDiffError(Exception):
	pass


def _poly_dict_add(p1: dict[int, Fraction], p2: dict[int, Fraction], sign: int = 1) -> dict[int, Fraction]:
	res = dict(p1)
	for k, v in p2.items():
		res[k] = res.get(k, Fraction(0)) + sign * v
		if res[k] == 0:
			del res[k]
	return res


def _poly_dict_mul(p1: dict[int, Fraction], p2: dict[int, Fraction]) -> dict[int, Fraction]:
	res: dict[int, Fraction] = {}
	for k1, v1 in p1.items():
		for k2, v2 in p2.items():
			deg = k1 + k2
			res[deg] = res.get(deg, Fraction(0)) + v1 * v2
			if res[deg] == 0:
				del res[deg]
	return res


def _ast_to_poly_dict(node: ast.AST, var_name: str, local_consts: dict[str, float]) -> dict[int, Fraction]:
	if isinstance(node, ast.Expression):
		return _ast_to_poly_dict(node.body, var_name, local_consts)
	if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
		v = Fraction(node.value).limit_denominator(1000000)
		return {0: v} if v != 0 else {}
	if isinstance(node, ast.Name):
		if node.id == var_name:
			return {1: Fraction(1)}
		if node.id in local_consts:
			v = Fraction(local_consts[node.id]).limit_denominator(1000000)
			return {0: v} if v != 0 else {}
		if node.id in _USER_VARIABLES:
			v = Fraction(_USER_VARIABLES[node.id]).limit_denominator(1000000)
			return {0: v} if v != 0 else {}
		raise _SymbolicPolyError(f"Biến phụ thuộc khác: {node.id}")
	if isinstance(node, ast.UnaryOp):
		sub = _ast_to_poly_dict(node.operand, var_name, local_consts)
		if isinstance(node.op, ast.UAdd):
			return sub
		if isinstance(node.op, ast.USub):
			return {k: -v for k, v in sub.items()}
		raise _SymbolicPolyError("Toán tử 1 ngôi không hỗ trợ")
	if isinstance(node, ast.BinOp):
		if isinstance(node.op, ast.Add):
			return _poly_dict_add(_ast_to_poly_dict(node.left, var_name, local_consts), _ast_to_poly_dict(node.right, var_name, local_consts), 1)
		if isinstance(node.op, ast.Sub):
			return _poly_dict_add(_ast_to_poly_dict(node.left, var_name, local_consts), _ast_to_poly_dict(node.right, var_name, local_consts), -1)
		if isinstance(node.op, ast.Mult):
			return _poly_dict_mul(_ast_to_poly_dict(node.left, var_name, local_consts), _ast_to_poly_dict(node.right, var_name, local_consts))
		if isinstance(node.op, ast.Div):
			left_p = _ast_to_poly_dict(node.left, var_name, local_consts)
			right_p = _ast_to_poly_dict(node.right, var_name, local_consts)
			if list(right_p.keys()) == [0] and right_p[0] != 0:
				c = right_p[0]
				return {k: v / c for k, v in left_p.items()}
			raise _SymbolicPolyError("Mẫu số chứa biến")
		if isinstance(node.op, ast.Pow):
			left_p = _ast_to_poly_dict(node.left, var_name, local_consts)
			right_p = _ast_to_poly_dict(node.right, var_name, local_consts)
			if not right_p:
				return {0: Fraction(1)}
			if list(right_p.keys()) == [0] and right_p[0].denominator == 1 and 0 <= right_p[0].numerator <= 16:
				exp_n = int(right_p[0].numerator)
				res = {0: Fraction(1)}
				for _ in range(exp_n):
					res = _poly_dict_mul(res, left_p)
				return res
			raise _SymbolicPolyError("Số mũ không nguyên dương")
	raise _SymbolicPolyError("Không phải đa thức")


def _extract_exact_poly_coeffs(expr_str: str, var_name: str = "x", ans_val: float = 0.0) -> list[Fraction] | None:
	try:
		prep = _preprocess_math_expr(expr_str)
		tree = ast.parse(prep, mode="eval")
		p_dict = _ast_to_poly_dict(tree, var_name, {"Ans": ans_val, "ans": ans_val, "pi": math.pi, "e": math.e})
		if not p_dict:
			return [Fraction(0)]
		max_d = max(p_dict.keys())
		return [p_dict.get(k, Fraction(0)) for k in range(max_d + 1)]
	except Exception:
		return None


def _format_poly_coeffs(coeffs: list[Fraction], var: str = "x") -> str:
	c_trim = _poly_trim(coeffs)
	deg = _poly_deg(c_trim)
	if deg <= 0:
		return _format_fraction_cell(c_trim[0] if c_trim else Fraction(0), prefer_fraction=True)
	terms: list[tuple[str, str]] = []
	for power in range(deg, -1, -1):
		c_fr = c_trim[power]
		if c_fr == 0:
			continue
		abs_c = abs(c_fr)
		c_str = str(abs_c.numerator) if abs_c.denominator == 1 else f"({abs_c.numerator}/{abs_c.denominator})"
		sign_str = "-" if c_fr < 0 else "+"
		if power == 0:
			term_body = c_str
		elif power == 1:
			term_body = var if c_str == "1" else f"{c_str}*{var}"
		else:
			term_body = f"{var}^{power}" if c_str == "1" else f"{c_str}*{var}^{power}"
		terms.append((sign_str, term_body))
	if not terms:
		return "0"
	first_sign, first_body = terms[0]
	out = f"-{first_body}" if first_sign == "-" else first_body
	for s_str, b_str in terms[1:]:
		out += f" {s_str} {b_str}"
	return out


def _ast_num(val: int | float) -> ast.Constant:
	return ast.Constant(value=val)


def _ast_unary(op: ast.unaryop, operand: ast.AST) -> ast.AST:
	if isinstance(op, ast.USub):
		if isinstance(operand, ast.Constant) and isinstance(operand.value, (int, float)):
			return _ast_num(-operand.value)
		if isinstance(operand, ast.UnaryOp) and isinstance(operand.op, ast.USub):
			return operand.operand
	if isinstance(op, ast.UAdd):
		return operand
	return ast.UnaryOp(op=op, operand=operand)


def _ast_bin(left: ast.AST, op: ast.operator, right: ast.AST) -> ast.AST:
	if isinstance(op, ast.Add):
		if isinstance(left, ast.Constant) and left.value == 0:
			return right
		if isinstance(right, ast.Constant) and right.value == 0:
			return left
		if isinstance(left, ast.Constant) and isinstance(right, ast.Constant):
			return _ast_num(left.value + right.value)
	elif isinstance(op, ast.Sub):
		if isinstance(right, ast.Constant) and right.value == 0:
			return left
		if isinstance(left, ast.Constant) and left.value == 0:
			return _ast_unary(ast.USub(), right)
		if isinstance(left, ast.Constant) and isinstance(right, ast.Constant):
			return _ast_num(left.value - right.value)
		if ast.dump(left) == ast.dump(right):
			return _ast_num(0)
		if isinstance(left, ast.BinOp) and isinstance(left.op, ast.Add) and ast.dump(left.right) == ast.dump(right):
			return left.left
		if isinstance(left, ast.BinOp) and isinstance(left.op, ast.Add) and ast.dump(left.left) == ast.dump(right):
			return left.right
	elif isinstance(op, ast.Mult):
		if (isinstance(left, ast.Constant) and left.value == 0) or (isinstance(right, ast.Constant) and right.value == 0):
			return _ast_num(0)
		if isinstance(left, ast.Constant) and left.value == 1:
			return right
		if isinstance(right, ast.Constant) and right.value == 1:
			return left
		if isinstance(left, ast.Constant) and left.value == -1:
			return _ast_unary(ast.USub(), right)
		if isinstance(right, ast.Constant) and right.value == -1:
			return _ast_unary(ast.USub(), left)
		if isinstance(left, ast.Constant) and isinstance(right, ast.Constant):
			return _ast_num(left.value * right.value)
		if isinstance(right, ast.BinOp) and isinstance(right.op, ast.Div) and ast.dump(left) == ast.dump(right.right):
			return right.left
		if isinstance(left, ast.BinOp) and isinstance(left.op, ast.Div) and ast.dump(right) == ast.dump(left.right):
			return left.left
	elif isinstance(op, ast.Div):
		if isinstance(left, ast.Constant) and left.value == 0:
			return _ast_num(0)
		if isinstance(right, ast.Constant) and right.value == 1:
			return left
		if ast.dump(left) == ast.dump(right):
			return _ast_num(1)
	elif isinstance(op, ast.Pow):
		if isinstance(right, ast.Constant) and right.value == 0:
			return _ast_num(1)
		if isinstance(right, ast.Constant) and right.value == 1:
			return left
		if isinstance(left, ast.Constant) and left.value == 0:
			return _ast_num(0)
		if isinstance(left, ast.Constant) and left.value == 1:
			return _ast_num(1)
	return ast.BinOp(left=left, op=op, right=right)


def _ast_call(func_name: str, *args: ast.AST) -> ast.Call:
	return ast.Call(func=ast.Name(id=func_name, ctx=ast.Load()), args=list(args), keywords=[])


def _ast_depends_on(node: ast.AST, var_name: str) -> bool:
	for sub in ast.walk(node):
		if isinstance(sub, ast.Name) and sub.id == var_name:
			return True
	return False


def _ast_diff(node: ast.AST, var_name: str) -> ast.AST:
	if isinstance(node, ast.Expression):
		return ast.Expression(body=_ast_diff(node.body, var_name))
	if isinstance(node, ast.Constant):
		return _ast_num(0)
	if isinstance(node, ast.Name):
		return _ast_num(1) if node.id == var_name else _ast_num(0)
	if isinstance(node, ast.UnaryOp):
		if isinstance(node.op, (ast.UAdd, ast.USub)):
			return _ast_unary(node.op, _ast_diff(node.operand, var_name))
		raise _SymbolicDiffError("Toán tử 1 ngôi không hỗ trợ đạo hàm ký hiệu")
	if isinstance(node, ast.BinOp):
		u, v = node.left, node.right
		du = _ast_diff(u, var_name)
		dv = _ast_diff(v, var_name)
		if isinstance(node.op, ast.Add):
			return _ast_bin(du, ast.Add(), dv)
		if isinstance(node.op, ast.Sub):
			return _ast_bin(du, ast.Sub(), dv)
		if isinstance(node.op, ast.Mult):
			return _ast_bin(_ast_bin(du, ast.Mult(), v), ast.Add(), _ast_bin(u, ast.Mult(), dv))
		if isinstance(node.op, ast.Div):
			num = _ast_bin(_ast_bin(du, ast.Mult(), v), ast.Sub(), _ast_bin(u, ast.Mult(), dv))
			den = _ast_bin(v, ast.Pow(), _ast_num(2))
			return _ast_bin(num, ast.Div(), den)
		if isinstance(node.op, ast.Pow):
			if not _ast_depends_on(v, var_name):
				c_minus_1 = _ast_bin(v, ast.Sub(), _ast_num(1))
				return _ast_bin(_ast_bin(v, ast.Mult(), _ast_bin(u, ast.Pow(), c_minus_1)), ast.Mult(), du)
			if not _ast_depends_on(u, var_name):
				if isinstance(u, ast.Name) and u.id in ("e", "E"):
					return _ast_bin(node, ast.Mult(), dv)
				return _ast_bin(_ast_bin(node, ast.Mult(), _ast_call("ln", u)), ast.Mult(), dv)
			term1 = _ast_bin(dv, ast.Mult(), _ast_call("ln", u))
			term2 = _ast_bin(_ast_bin(v, ast.Mult(), du), ast.Div(), u)
			return _ast_bin(node, ast.Mult(), _ast_bin(term1, ast.Add(), term2))
		raise _SymbolicDiffError("Toán tử 2 ngôi không hỗ trợ")
	if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
		fn = node.func.id
		args = node.args
		if not any(_ast_depends_on(a, var_name) for a in args):
			return _ast_num(0)
		if len(args) == 1:
			u = args[0]
			du = _ast_diff(u, var_name)
			if fn == "sin":
				return _ast_bin(_ast_call("cos", u), ast.Mult(), du)
			if fn == "cos":
				return _ast_bin(_ast_unary(ast.USub(), _ast_call("sin", u)), ast.Mult(), du)
			if fn == "tan":
				return _ast_bin(_ast_bin(_ast_num(1), ast.Div(), _ast_bin(_ast_call("cos", u), ast.Pow(), _ast_num(2))), ast.Mult(), du)
			if fn == "cot":
				return _ast_bin(_ast_unary(ast.USub(), _ast_bin(_ast_num(1), ast.Div(), _ast_bin(_ast_call("sin", u), ast.Pow(), _ast_num(2)))), ast.Mult(), du)
			if fn == "exp":
				return _ast_bin(_ast_call("exp", u), ast.Mult(), du)
			if fn in ("ln", "log"):
				return _ast_bin(du, ast.Div(), u)
			if fn == "log10":
				return _ast_bin(du, ast.Div(), _ast_bin(u, ast.Mult(), _ast_call("ln", _ast_num(10))))
			if fn == "log2":
				return _ast_bin(du, ast.Div(), _ast_bin(u, ast.Mult(), _ast_call("ln", _ast_num(2))))
			if fn == "sqrt":
				return _ast_bin(du, ast.Div(), _ast_bin(_ast_num(2), ast.Mult(), _ast_call("sqrt", u)))
			if fn == "cbrt":
				return _ast_bin(du, ast.Div(), _ast_bin(_ast_num(3), ast.Mult(), _ast_bin(u, ast.Pow(), _ast_bin(_ast_num(2), ast.Div(), _ast_num(3)))))
			if fn == "asin":
				return _ast_bin(du, ast.Div(), _ast_call("sqrt", _ast_bin(_ast_num(1), ast.Sub(), _ast_bin(u, ast.Pow(), _ast_num(2)))))
			if fn == "acos":
				return _ast_unary(ast.USub(), _ast_bin(du, ast.Div(), _ast_call("sqrt", _ast_bin(_ast_num(1), ast.Sub(), _ast_bin(u, ast.Pow(), _ast_num(2))))))
			if fn == "atan":
				return _ast_bin(du, ast.Div(), _ast_bin(_ast_num(1), ast.Add(), _ast_bin(u, ast.Pow(), _ast_num(2))))
			if fn == "sinh":
				return _ast_bin(_ast_call("cosh", u), ast.Mult(), du)
			if fn == "cosh":
				return _ast_bin(_ast_call("sinh", u), ast.Mult(), du)
			if fn == "tanh":
				return _ast_bin(_ast_bin(_ast_num(1), ast.Div(), _ast_bin(_ast_call("cosh", u), ast.Pow(), _ast_num(2))), ast.Mult(), du)
		elif len(args) == 2:
			if fn == "log" and not _ast_depends_on(args[1], var_name):
				u, base = args[0], args[1]
				du = _ast_diff(u, var_name)
				return _ast_bin(du, ast.Div(), _ast_bin(u, ast.Mult(), _ast_call("ln", base)))
			if fn == "root" and not _ast_depends_on(args[0], var_name):
				n_node, u = args[0], args[1]
				return _ast_diff(_ast_bin(u, ast.Pow(), _ast_bin(_ast_num(1), ast.Div(), n_node)), var_name)
	raise _SymbolicDiffError("Biểu thức chứa hàm đặc biệt không khả vi ký hiệu")


def _symbolic_derivative_formula(expr_str: str, var: str = "x", order: int = 1, ans_val: float = 0.0) -> str:
	poly_c = _extract_exact_poly_coeffs(expr_str, var_name=var, ans_val=ans_val)
	if poly_c is not None:
		cur = poly_c
		for _ in range(order):
			cur = _poly_deriv_list(cur)
		return _format_poly_coeffs(cur, var=var)
	try:
		prep = _preprocess_math_expr(expr_str)
		tree = ast.parse(prep, mode="eval")
		for _ in range(order):
			tree = _ast_diff(tree, var)
		ast.fix_missing_locations(tree)
		if hasattr(ast, "unparse"):
			return ast.unparse(tree.body).replace("**", "^")
	except Exception:
		pass
	return ""


def _build_symbolic_or_numerical_1d_deriv(
	expr_str: str, var_name: str = "x", order: int = 1, ans_val: float = 0.0
) -> Callable[[float], float]:
	poly_c = _extract_exact_poly_coeffs(expr_str, var_name=var_name, ans_val=ans_val)
	if poly_c is not None:
		cur = poly_c
		for _ in range(order):
			cur = _poly_deriv_list(cur)
		f_coeffs = [float(c) for c in cur]
		return lambda v: _poly_eval_float(f_coeffs, v)
	try:
		prep = _preprocess_math_expr(expr_str)
		tree = ast.parse(prep, mode="eval")
		for _ in range(order):
			tree = _ast_diff(tree, var_name)
		ast.fix_missing_locations(tree)
		code = compile(tree, "<ast_diff>", "eval")

		def _eval_d(v: float) -> float:
			env = dict(_SAFE_MATH_ENV)
			env.update(_USER_VARIABLES)
			env.update({var_name: v, "x": v, "Ans": ans_val, "ans": ans_val})
			return float(eval(code, env, {}))

		return _eval_d
	except Exception:
		base_func = lambda v: _safe_eval_expr(expr_str, {var_name: v, "x": v, "Ans": ans_val, "ans": ans_val})
		return lambda v: _numerical_derivative(base_func, v, order=order)


def _numerical_derivative(func: Callable[[float], float], x0: float, order: int = 1) -> float:
	h = max(1e-3, abs(x0) * 1e-3) if order == 1 else max(2e-3, abs(x0) * 2e-3)

	if order == 1:
		# Kiểm tra đạo hàm một phía (trái/phải) để phát hiện điểm gãy/không khả vi như |x| tại x = 0
		try:
			f0 = func(x0)
			h1 = max(1e-5, abs(x0) * 1e-5)
			h2 = h1 * 0.25
			dr1 = (func(x0 + h1) - f0) / h1
			dr2 = (func(x0 + h2) - f0) / h2
			dl1 = (f0 - func(x0 - h1)) / h1
			dl2 = (f0 - func(x0 - h2)) / h2
			if all(math.isfinite(v) for v in (dr1, dr2, dl1, dl2)):
				scale_lr = max(1.0, abs(dr2), abs(dl2))
				right_stable = abs(dr2 - dr1) <= 1e-2 * scale_lr
				left_stable = abs(dl2 - dl1) <= 1e-2 * scale_lr
				if right_stable and left_stable and abs(dr2 - dl2) > 5e-3 * scale_lr:
					raise ValueError(
						f"Hàm số không khả vi tại x = {x0:g} (đạo hàm trái f'_- ≈ {dl2:.6g} ≠ đạo hàm phải f'_+ ≈ {dr2:.6g})."
					)
		except ValueError:
			raise
		except Exception:
			pass

	def _central_diff(step: float) -> float:
		if order == 1:
			return (
				-func(x0 + 2 * step)
				+ 8 * func(x0 + step)
				- 8 * func(x0 - step)
				+ func(x0 - 2 * step)
			) / (12.0 * step)
		if order == 2:
			return (
				-func(x0 + 2 * step)
				+ 16 * func(x0 + step)
				- 30 * func(x0)
				+ 16 * func(x0 - step)
				- func(x0 - 2 * step)
			) / (12.0 * (step**2))
		if order == 3:
			return (
				-func(x0 + 3 * step)
				+ 8 * func(x0 + 2 * step)
				- 13 * func(x0 + step)
				+ 13 * func(x0 - step)
				- 8 * func(x0 - 2 * step)
				+ func(x0 - 3 * step)
			) / (8.0 * (step**3))
		if order == 4:
			return (
				func(x0 + 2 * step)
				- 4 * func(x0 + step)
				+ 6 * func(x0)
				- 4 * func(x0 - step)
				+ func(x0 - 2 * step)
			) / (step**4)
		return (_numerical_derivative(func, x0 + step, order - 1) - _numerical_derivative(func, x0 - step, order - 1)) / (2.0 * step)

	d1 = _central_diff(h)
	d2 = _central_diff(h / 2.0)
	return (16.0 * d2 - d1) / 15.0


def _detect_two_var_names(expr_str: str, second_expr: str = "") -> tuple[str, str]:
	prep = _preprocess_math_expr(expr_str + " " + second_expr)
	candidates: list[str] = []
	for m_tok in re.finditer(r"\b([a-zA-Z_][a-zA-Z0-9_]*)\b(?!\s*\()", prep):
		tok = m_tok.group(1)
		if tok not in _ALWAYS_CONST_NAMES and tok not in _USER_VARIABLES and tok not in candidates:
			candidates.append(tok)
	for pair in (("x", "y"), ("Q1", "Q2"), ("q1", "q2"), ("K", "L"), ("x1", "x2"), ("X", "Y")):
		if pair[0] in candidates and pair[1] in candidates:
			return pair
	if len(candidates) >= 2:
		return candidates[0], candidates[1]
	if len(candidates) == 1:
		v1 = candidates[0]
		return (v1, "y" if v1 != "y" else "x")
	return ("x", "y")


def _partial_derivatives_2d(
	f2d: Callable[[float, float], float], x0: float, y0: float
) -> tuple[float, float, float, float, float]:
	hx = max(1e-4, abs(x0) * 1e-4)
	hy = max(1e-4, abs(y0) * 1e-4)
	fx = _numerical_derivative(lambda x: f2d(x, y0), x0, order=1)
	fy = _numerical_derivative(lambda y: f2d(x0, y), y0, order=1)
	fxx = _numerical_derivative(lambda x: f2d(x, y0), x0, order=2)
	fyy = _numerical_derivative(lambda y: f2d(x0, y), y0, order=2)
	fxy = (
		f2d(x0 + hx, y0 + hy)
		- f2d(x0 + hx, y0 - hy)
		- f2d(x0 - hx, y0 + hy)
		+ f2d(x0 - hx, y0 - hy)
	) / (4.0 * hx * hy)
	return fx, fy, fxx, fxy, fyy


def _build_2d_evaluator_and_partials(
	expr_str: str, var1: str = "x", var2: str = "y", ans_val: float = 0.0
) -> tuple[Callable[[float, float], float], Callable[[float, float], tuple[float, float, float, float, float]]]:
	f2d = lambda u, v: _safe_eval_expr(expr_str, {var1: u, var2: v, "x": u, "y": v, "Ans": ans_val, "ans": ans_val})
	try:
		prep = _preprocess_math_expr(expr_str)
		tree = ast.parse(prep, mode="eval")
		t_fx = _ast_diff(tree, var1)
		t_fy = _ast_diff(tree, var2)
		t_fxx = _ast_diff(t_fx, var1)
		t_fxy = _ast_diff(t_fx, var2)
		t_fyy = _ast_diff(t_fy, var2)
		for t in (t_fx, t_fy, t_fxx, t_fxy, t_fyy):
			ast.fix_missing_locations(t)
		c_fx = compile(t_fx, "<fx>", "eval")
		c_fy = compile(t_fy, "<fy>", "eval")
		c_fxx = compile(t_fxx, "<fxx>", "eval")
		c_fxy = compile(t_fxy, "<fxy>", "eval")
		c_fyy = compile(t_fyy, "<fyy>", "eval")

		def _exact_partials(u: float, v: float) -> tuple[float, float, float, float, float]:
			env = dict(_SAFE_MATH_ENV)
			env.update(_USER_VARIABLES)
			env.update({var1: u, var2: v, "x": u, "y": v, "Ans": ans_val, "ans": ans_val})
			return (
				float(eval(c_fx, env, {})),
				float(eval(c_fy, env, {})),
				float(eval(c_fxx, env, {})),
				float(eval(c_fxy, env, {})),
				float(eval(c_fyy, env, {})),
			)

		return f2d, _exact_partials
	except Exception:
		return f2d, lambda u, v: _partial_derivatives_2d(f2d, u, v)


_GL16_NODES_POS = (
	0.09501250983763744,
	0.28160355077925891,
	0.45801677765722739,
	0.61787624440264375,
	0.75540440835500303,
	0.86563120238783174,
	0.94457502307323258,
	0.98940093499164993,
)
_GL16_WEIGHTS_POS = (
	0.18945061045506850,
	0.18260341504492359,
	0.16915651939500254,
	0.14959598881657673,
	0.12462897125553387,
	0.09515851168249278,
	0.06225352393864789,
	0.02715245941175409,
)


def _gauss_legendre_16_panel(func: Callable[[float], float], a: float, b: float) -> float:
	mid = 0.5 * (a + b)
	half = 0.5 * (b - a)
	s = 0.0
	for node, weight in zip(_GL16_NODES_POS, _GL16_WEIGHTS_POS):
		dx = half * node
		s += weight * (func(mid - dx) + func(mid + dx))
	return half * s


def _adaptive_definite_integral(func: Callable[[float], float], a: float, b: float, subintervals: int = 32) -> float:
	if abs(b - a) <= 1e-15:
		return 0.0
	sign = 1.0
	if a > b:
		a, b = b, a
		sign = -1.0

	if math.isinf(a) and math.isinf(b):
		def trans_both(t: float) -> float:
			denom = 1.0 - t * t
			if abs(denom) <= 1e-15:
				return 0.0
			x = t / denom
			jac = (1.0 + t * t) / (denom * denom)
			try:
				v = func(x) * jac
				return v if math.isfinite(v) else 0.0
			except Exception:
				return 0.0
		return sign * _adaptive_definite_integral(trans_both, -1.0, 1.0, subintervals=64)

	if math.isinf(b):
		def trans_up(t: float) -> float:
			denom = 1.0 - t
			if abs(denom) <= 1e-15:
				return 0.0
			x = a + t / denom
			try:
				v = func(x) / (denom * denom)
				return v if math.isfinite(v) else 0.0
			except Exception:
				return 0.0
		return sign * _adaptive_definite_integral(trans_up, 0.0, 1.0, subintervals=64)

	if math.isinf(a):
		def trans_low(t: float) -> float:
			denom = 1.0 - t
			if abs(denom) <= 1e-15:
				return 0.0
			x = b - t / denom
			try:
				v = func(x) / (denom * denom)
				return v if math.isfinite(v) else 0.0
			except Exception:
				return 0.0
		return sign * _adaptive_definite_integral(trans_low, 0.0, 1.0, subintervals=64)

	# Kiểm tra điểm kỳ dị nằm BÊN TRONG khoảng (a, b) (ví dụ 1/x^2, 1/sqrt(|x|) trên [-1, 1])
	if subintervals <= 64:
		interior_sings: list[float] = []
		# Kiểm tra nhanh các điểm đặc biệt và lưới mẫu bên trong (a, b)
		probe_n = 200
		probe_step = (b - a) / probe_n
		vals_abs: list[tuple[float, float]] = []
		for i in range(1, probe_n):
			xp = a + i * probe_step
			try:
				vp = func(xp)
				if not math.isfinite(vp):
					interior_sings.append(xp)
				else:
					vals_abs.append((xp, abs(vp)))
			except Exception:
				interior_sings.append(xp)
		if not interior_sings and vals_abs:
			sorted_v = sorted(v for _, v in vals_abs)
			med_v = sorted_v[len(sorted_v) // 2]
			thresh = max(500.0, med_v * 200.0)
			for idx_p in range(1, len(vals_abs) - 1):
				xp, vp = vals_abs[idx_p]
				if vp > thresh and vp >= vals_abs[idx_p - 1][1] and vp >= vals_abs[idx_p + 1][1]:
					# Tinh chỉnh vị trí cực đại/kỳ dị bằng tìm kiếm tam phân trên [xp - probe_step, xp + probe_step]
					l_s, r_s = xp - probe_step, xp + probe_step
					for _ in range(30):
						m1 = l_s + (r_s - l_s) / 3.0
						m2 = r_s - (r_s - l_s) / 3.0
						try:
							v1 = abs(func(m1))
							if not math.isfinite(v1):
								v1 = float("inf")
						except Exception:
							v1 = float("inf")
						try:
							v2 = abs(func(m2))
							if not math.isfinite(v2):
								v2 = float("inf")
						except Exception:
							v2 = float("inf")
						if v1 < v2:
							l_s = m1
						else:
							r_s = m2
					sing_x = 0.5 * (l_s + r_s)
					if abs(sing_x) < 1e-7:
						sing_x = 0.0
					if a + 1e-9 < sing_x < b - 1e-9:
						interior_sings.append(sing_x)
		if interior_sings:
			# Loại trùng điểm kỳ dị gần nhau
			interior_sings.sort()
			dedup_sings: list[float] = []
			for sx in interior_sings:
				if not dedup_sings or abs(sx - dedup_sings[-1]) > 1e-5 * max(1.0, b - a):
					dedup_sings.append(sx)
			pts = [a] + dedup_sings + [b]
			total_split = 0.0
			for j in range(len(pts) - 1):
				total_split += _adaptive_definite_integral(func, pts[j], pts[j + 1], subintervals=65)
			return sign * total_split

	# Kiểm tra kỳ dị hoặc độ dốc lớn tại cận a, b (ví dụ 1/sqrt(x), ln(x), 1/sqrt(1-x^2))
	singular_endpoint = False
	try:
		mid_v = abs(func(0.5 * (a + b)))
	except Exception:
		mid_v = 1.0
	for pt in (a, b, a + (b - a) * 1e-9, b - (b - a) * 1e-9):
		try:
			v = func(pt)
			if not math.isfinite(v) or abs(v) > max(100.0, mid_v * 50.0):
				singular_endpoint = True
				break
		except Exception:
			singular_endpoint = True
			break
	if not singular_endpoint and (b - a) > 1e-12:
		try:
			d_ep = (b - a) * 1e-8
			slope_a = abs(func(a + d_ep) - func(a)) / d_ep
			slope_b = abs(func(b) - func(b - d_ep)) / d_ep
			if not (math.isfinite(slope_a) and math.isfinite(slope_b)) or max(slope_a, slope_b) > max(500.0, mid_v * 200.0):
				singular_endpoint = True
		except Exception:
			singular_endpoint = True

	if singular_endpoint:
		# Kiểm tra phân kỳ tại cận a và b bằng so sánh bậc hội tụ |f(a+eps)*eps| khi eps -> 0
		span = b - a
		for is_left in (True, False):
			try:
				e1 = span * 1e-6
				e2 = span * 1e-9
				x1 = (a + e1) if is_left else (b - e1)
				x2 = (a + e2) if is_left else (b - e2)
				v1 = abs(func(x1))
				v2 = abs(func(x2))
				if math.isfinite(v1) and math.isfinite(v2) and v1 > 10.0 and v2 > 10.0:
					# Nếu |f(x)| ~ 1/eps^p với p >= 0.98 thì v2*e2 >= 0.85 * v1*e1 (không tiến về 0) -> PHÂN KỲ
					if (v2 * e2) >= 0.85 * (v1 * e1) and (v2 * e2) > 1e-4:
						raise ValueError("Tích phân suy rộng PHÂN KỲ (không hội tụ về giá trị hữu hạn).")
			except ValueError:
				raise
			except Exception:
				pass

		half_span = 0.5 * (b - a)

		def left_integrand(t: float) -> float:
			if t <= 0.0:
				return 0.0
			t3 = t * t * t
			x = a + half_span * (t3 * t)
			try:
				v = func(x) * (4.0 * half_span * t3)
				return v if math.isfinite(v) else 0.0
			except Exception:
				return 0.0

		def right_integrand(t: float) -> float:
			if t <= 0.0:
				return 0.0
			t3 = t * t * t
			x = b - half_span * (t3 * t)
			try:
				v = func(x) * (4.0 * half_span * t3)
				return v if math.isfinite(v) else 0.0
			except Exception:
				return 0.0

		def _eval_sing(n_subs: int) -> float:
			step_t = 1.0 / n_subs
			s_val = 0.0
			for i in range(n_subs):
				t0, t1 = i * step_t, (i + 1) * step_t
				s_val += _gauss_legendre_16_panel(left_integrand, t0, t1)
				s_val += _gauss_legendre_16_panel(right_integrand, t0, t1)
			return s_val

		half_subs = max(16, subintervals // 2)
		val1 = _eval_sing(half_subs)
		val2 = _eval_sing(half_subs * 2)
		if abs(val2) > 100.0 and abs(val2 - val1) > 0.25 * abs(val2):
			raise ValueError("Tích phân suy rộng PHÂN KỲ (không hội tụ về giá trị hữu hạn).")
		return sign * val2

	step = (b - a) / subintervals
	total = 0.0
	for i in range(subintervals):
		x_left = a + i * step
		x_right = x_left + step
		total += _gauss_legendre_16_panel(func, x_left, x_right)
	return sign * total


def _find_real_roots(func: Callable[[float], float], low: float = -100.0, high: float = 100.0, steps: int = 2000) -> list[float]:
	roots: list[float] = []
	dx = (high - low) / steps
	prev_x = low
	try:
		prev_y = func(prev_x)
	except Exception:
		prev_y = float("nan")

	def _add_unique(r: float) -> None:
		if not math.isfinite(r):
			return
		try:
			fv = func(r)
			dfv = _numerical_derivative(func, r, 1)
			# Nếu đạo hàm cấp 1 cũng gần bằng 0 (nghiệm kép/bội), dùng bước lặp Newton suy rộng u = f/f' hoặc tìm nghiệm của f'=0
			if abs(dfv) < 1e-3 and abs(fv) <= 1e-5:
				d2v = _numerical_derivative(func, r, 2)
				if abs(d2v) > 1e-6:
					r_refined = r - dfv / d2v
					if abs(func(r_refined)) <= abs(fv) + 1e-9:
						r = r_refined
						fv = func(r)
						dfv = _numerical_derivative(func, r, 1)
			tol = max(1e-5, abs(dfv) * 1e-6)
			if abs(fv) > tol:
				return
		except Exception:
			return
		if abs(r) < 1e-9:
			r = 0.0
		if abs(r - round(r)) <= 1e-5:
			try:
				if abs(func(float(round(r)))) <= abs(func(r)) + 1e-10:
					r = float(round(r))
			except Exception:
				pass
		for idx_ex, existing in enumerate(roots):
			if abs(existing - r) <= max(1e-4, abs(r) * 1e-4):
				if abs(func(r)) < abs(func(existing)):
					roots[idx_ex] = r
				return
		roots.append(r)

	for i in range(1, steps + 1):
		cur_x = low + i * dx
		try:
			cur_y = func(cur_x)
		except Exception:
			prev_x, prev_y = cur_x, float("nan")
			continue

		if math.isfinite(cur_y) and abs(cur_y) <= 1e-11:
			_is_genuine_hit = False
			_h_chk = max(1e-4, dx * 0.5)
			if cur_y == 0.0:
				# Kiểm tra chống lỗi tràn dưới IEEE-754 (underflow) kiểu exp(-800) == 0.0
				try:
					_fl0 = func(cur_x - _h_chk)
					_fr0 = func(cur_x + _h_chk)
					if _fl0 == 0.0 and _fr0 == 0.0:
						# Tìm điểm gần nhất có giá trị khác 0 để kiểm tra biên chuyển tiếp (chia đôi 24 bước)
						_is_underflow = False
						_nz_anchor = None
						for _cand_a in (0.0, 1.0, -1.0, cur_x * 0.5, cur_x * 0.1):
							try:
								_va = func(_cand_a)
								if math.isfinite(_va) and _va != 0.0:
									_nz_anchor = _cand_a
									break
							except Exception:
								pass
						if _nz_anchor is not None:
							_z_pt, _nz_pt = cur_x, _nz_anchor
							_last_nz_val = abs(func(_nz_pt))
							for _ in range(28):
								_mid_u = 0.5 * (_z_pt + _nz_pt)
								try:
									_vm = func(_mid_u)
									if not math.isfinite(_vm):
										break
									if _vm == 0.0:
										_z_pt = _mid_u
									else:
										_nz_pt = _mid_u
										_last_nz_val = abs(_vm)
								except Exception:
									break
							# Nếu ngay sát biên chuyển tiếp về 0 mà |f| < 1e-40 thì chắc chắn là underflow (exp(-x), exp(-x^2))
							if _last_nz_val < 1e-40:
								_is_underflow = True
						_is_genuine_hit = not _is_underflow
					else:
						_nz = [abs(v) for v in (_fl0, _fr0) if math.isfinite(v) and v != 0.0]
						_is_genuine_hit = bool(_nz and max(_nz) >= 1e-40)
				except Exception:
					_is_genuine_hit = True
			else:
				# Dùng so sánh dấu tường minh (tránh (-1e-170)*(-1e-170) underflow thành 0.0)
				try:
					_fl0 = func(cur_x - _h_chk)
					_fr0 = func(cur_x + _h_chk)
					if math.isfinite(_fl0) and math.isfinite(_fr0):
						_opp_sign = (_fl0 < 0.0 and _fr0 > 0.0) or (_fl0 > 0.0 and _fr0 < 0.0)
						if _opp_sign:
							_is_genuine_hit = True
						elif abs(cur_y) < min(abs(_fl0), abs(_fr0)) * 0.5:
							_is_genuine_hit = True
				except Exception:
					pass
			if _is_genuine_hit:
				_add_unique(cur_x)
		elif math.isfinite(prev_y) and math.isfinite(cur_y):
			if prev_y * cur_y < 0:
				a, b = prev_x, cur_x
				fa, fb = prev_y, cur_y
				for _ in range(60):
					mid = 0.5 * (a + b)
					try:
						fm = func(mid)
					except Exception:
						break
					if abs(fm) <= 1e-13 or abs(b - a) <= 1e-12:
						a = b = mid
						break
					if fa * fm <= 0:
						b, fb = mid, fm
					else:
						a, fa = mid, fm
				_add_unique(0.5 * (a + b))
			else:
				mid = 0.5 * (prev_x + cur_x)
				try:
					fm = func(mid)
					if abs(fm) < abs(prev_y) and abs(fm) < abs(cur_y) and abs(fm) < 1e-2:
						x_curr = mid
						for _ in range(25):
							f_val = func(x_curr)
							if abs(f_val) <= 1e-10:
								_add_unique(x_curr)
								break
							df = _numerical_derivative(func, x_curr, 1)
							if abs(df) <= 1e-12:
								break
							x_curr -= f_val / df
						if abs(func(x_curr)) <= 1e-7:
							_add_unique(x_curr)
				except Exception:
					pass

		prev_x, prev_y = cur_x, cur_y

	return sorted(roots)


def _find_real_roots_smart(
	func: Callable[[float], float],
	low: float | None = None,
	high: float | None = None,
	steps: int = 2400,
	expr_str: str = "",
	var_name: str = "x",
	ans_val: float = 0.0,
) -> list[float]:
	if expr_str:
		poly_c = _extract_exact_poly_coeffs(expr_str, var_name=var_name, ans_val=ans_val)
		if poly_c is not None and _poly_deg(poly_c) >= 1:
			rm_list = _solve_poly_all_real_roots(poly_c)
			rs = [r for r, _ in rm_list]
			if low is not None and high is not None:
				lo, hi = min(low, high), max(low, high)
				rs = [r for r in rs if lo - 1e-9 <= r <= hi + 1e-9]
			return rs

	if low is not None and high is not None:
		return _find_real_roots(func, low=low, high=high, steps=steps)

	found: list[float] = []

	def _merge(r_list: list[float]) -> None:
		for r in r_list:
			if not math.isfinite(r):
				continue
			if abs(r) < 1e-9:
				r = 0.0
			if abs(r - round(r)) <= 1e-5:
				try:
					if abs(func(float(round(r)))) <= abs(func(r)) + 1e-10:
						r = float(round(r))
				except Exception:
					pass
			if not any(abs(ex - r) <= max(1e-4, abs(r) * 1e-4) for ex in found):
				found.append(r)

	_merge(_find_real_roots(func, -100.0, 100.0, steps=2000))
	_merge(_find_real_roots(func, -10000.0, 10000.0, steps=2000))

	def _is_genuine_far_root(xc: float) -> bool:
		try:
			f0 = func(xc)
			if not math.isfinite(f0) or abs(f0) > 1e-7:
				return False
			h = max(1e-3, abs(xc) * 1e-4)
			fl = func(xc - h)
			fr = func(xc + h)
			if not (math.isfinite(fl) and math.isfinite(fr)):
				return False
			# Nghiệm thực sự: đổi dấu hoặc đạt cực tiểu địa phương của |f(x)| (loại bỏ tiệm cận ngang kiểu -1/x^2)
			if fl * fr < 0.0:
				return True
			if abs(f0) < min(abs(fl), abs(fr)) * 0.5:
				return True
			return False
		except Exception:
			return False

	for seed in (-1e6, -1e5, -20000.0, 20000.0, 1e5, 1e6):
		x_c = seed
		for _ in range(40):
			try:
				fv = func(x_c)
				if abs(fv) <= 1e-9:
					if _is_genuine_far_root(x_c):
						_merge([x_c])
					break
				dfv = _numerical_derivative(func, x_c, 1)
				if abs(dfv) <= 1e-13:
					break
				nxt = x_c - fv / dfv
				if not math.isfinite(nxt) or abs(nxt) > 1e9:
					break
				x_c = nxt
			except Exception:
				break

	return sorted(found)


def _detect_single_var_name(expr_str: str, default_var: str = "x") -> str:
	prep = _preprocess_math_expr(expr_str)
	candidates: list[str] = []
	for m_tok in re.finditer(r"\b([a-zA-Z_][a-zA-Z0-9_]*)\b(?!\s*\()", prep):
		tok = m_tok.group(1)
		if tok not in _ALWAYS_CONST_NAMES and tok not in _USER_VARIABLES:
			if tok not in candidates:
				candidates.append(tok)
	if default_var in candidates:
		return default_var
	if len(candidates) == 1:
		return candidates[0]
	return default_var


def _optimize_1d_function(
	expr_str: str,
	low: float | None = None,
	high: float | None = None,
	ans_val: float = 0.0,
	prefer_fraction: bool = True,
	mode: str = "opt",
	has_explicit_bounds: bool = False,
) -> tuple[str, str, str]:
	var_name = _detect_single_var_name(expr_str, default_var="x")
	if low is not None and high is not None and low > high:
		low, high = high, low

	func = lambda v: _safe_eval_expr(expr_str, {var_name: v, "x": v, "Ans": ans_val, "ans": ans_val})
	df_func = _build_symbolic_or_numerical_1d_deriv(expr_str, var_name=var_name, order=1, ans_val=ans_val)
	d2_func = _build_symbolic_or_numerical_1d_deriv(expr_str, var_name=var_name, order=2, ans_val=ans_val)

	sym_d = _symbolic_derivative_formula(expr_str, var=var_name, order=1, ans_val=ans_val)
	poly_c = _extract_exact_poly_coeffs(expr_str, var_name=var_name, ans_val=ans_val)
	if poly_c is not None and _poly_deg(poly_c) >= 2:
		d_poly = _poly_deriv_list(poly_c)
		crit_points = [r for r, _ in _solve_poly_all_real_roots(d_poly)]
		if has_explicit_bounds and low is not None and high is not None:
			crit_points = [r for r in crit_points if low - 1e-9 <= r <= high + 1e-9]
	elif has_explicit_bounds and low is not None and high is not None:
		crit_points = _find_real_roots_smart(df_func, low=low, high=high, steps=1600)
	else:
		crit_points = _find_real_roots_smart(df_func, low=None, high=None)

	# Bổ sung các điểm gãy không khả vi (ví dụ nghiệm bên trong abs(...))
	nonsmooth_pts: list[float] = []
	try:
		_prep_opt = _preprocess_math_expr(expr_str)
		_tree_opt = ast.parse(_prep_opt, mode="eval")
		_, _abs_nodes = _ast_collect_denominators_and_abs(_tree_opt, var_name)
		for _an in _abs_nodes:
			if hasattr(ast, "unparse"):
				_sub_e = ast.unparse(_an)
				_sub_p = _extract_exact_poly_coeffs(_sub_e, var_name=var_name, ans_val=ans_val)
				if _sub_p is not None and _poly_deg(_sub_p) >= 1:
					_cand_ns = [r for r, _ in _solve_poly_all_real_roots(_sub_p)]
				else:
					_sub_fn = lambda v, se=_sub_e: _safe_eval_expr(se, {var_name: v, "x": v, "Ans": ans_val, "ans": ans_val})
					if has_explicit_bounds and low is not None and high is not None:
						_cand_ns = _find_real_roots_smart(_sub_fn, low=low, high=high, steps=800)
					else:
						_cand_ns = _find_real_roots_smart(_sub_fn, low=None, high=None)
				for _r in _cand_ns:
					if has_explicit_bounds and low is not None and high is not None:
						if not (low - 1e-9 <= _r <= high + 1e-9):
							continue
					if not any(abs(_r - ex) <= 1e-5 * max(1.0, abs(_r)) for ex in crit_points):
						crit_points.append(_r)
						nonsmooth_pts.append(_r)
		crit_points.sort()
	except Exception:
		pass

	maxima: list[tuple[float, float]] = []
	minima: list[tuple[float, float]] = []
	inflections: list[tuple[float, float]] = []
	max_all_d2 = True
	min_all_d2 = True

	for cp in crit_points:
		try:
			y_val = func(cp)
			if not math.isfinite(y_val):
				continue
			is_ns = any(abs(cp - ns) <= 1e-5 * max(1.0, abs(cp)) for ns in nonsmooth_pts)
			eps = max(1e-3, abs(cp) * 1e-3)
			if is_ns:
				# Kiểm tra đổi dấu đạo hàm một phía quanh điểm gãy không khả vi
				dl = (func(cp) - func(cp - eps)) / eps
				dr = (func(cp + eps) - func(cp)) / eps
				if dl > 1e-9 and dr < -1e-9:
					maxima.append((cp, y_val))
					max_all_d2 = False
				elif dl < -1e-9 and dr > 1e-9:
					minima.append((cp, y_val))
					min_all_d2 = False
				else:
					inflections.append((cp, y_val))
				continue
			d2 = d2_func(cp)
			if d2 < -1e-6:
				maxima.append((cp, y_val))
			elif d2 > 1e-6:
				minima.append((cp, y_val))
			else:
				# Dùng dấu hiệu đạo hàm cấp 1 đổi dấu quanh điểm dừng để phân loại cực trị bậc cao (ví dụ x^4, -x^4, x^3)
				dl = df_func(cp - eps)
				dr = df_func(cp + eps)
				if dl > 1e-9 and dr < -1e-9:
					maxima.append((cp, y_val))
					max_all_d2 = False
				elif dl < -1e-9 and dr > 1e-9:
					minima.append((cp, y_val))
					min_all_d2 = False
				else:
					inflections.append((cp, y_val))
		except Exception:
			continue

	b_low = low if low is not None else -50.0
	b_high = high if high is not None else 50.0

	# Kiểm tra tiệm cận đứng / điểm gián đoạn không bị chặn bên trong đoạn [b_low, b_high]
	unbounded_pos = False
	unbounded_neg = False
	asymptote_pts: list[float] = []
	if has_explicit_bounds or mode in ("max", "min"):
		try:
			_prep_d = _preprocess_math_expr(expr_str)
			_tree_d = ast.parse(_prep_d, mode="eval")
			_den_nodes, _ = _ast_collect_denominators_and_abs(_tree_d, var_name)
			for _dn in _den_nodes:
				if hasattr(ast, "unparse"):
					_d_expr = ast.unparse(_dn)
					_d_fn = lambda v, de=_d_expr: _safe_eval_expr(de, {var_name: v, "x": v, "Ans": ans_val, "ans": ans_val})
					_d_roots = _find_real_roots_smart(_d_fn, low=b_low, high=b_high, steps=600, expr_str=_d_expr, var_name=var_name, ans_val=ans_val)
					for _p in _d_roots:
						if b_low - 1e-9 <= _p <= b_high + 1e-9:
							blow_pos = False
							blow_neg = False
							for _side in (-1.0, 1.0):
								_probe1 = _p + _side * 1e-4
								_probe2 = _p + _side * 1e-6
								if b_low <= _probe1 <= b_high and b_low <= _probe2 <= b_high:
									try:
										_v1, _v2 = func(_probe1), func(_probe2)
										if math.isfinite(_v1) and math.isfinite(_v2) and abs(_v2) > max(1e4, abs(_v1) * 10.0):
											if _v2 > 0:
												blow_pos = True
											else:
												blow_neg = True
									except Exception:
										pass
							if blow_pos or blow_neg:
								if blow_pos:
									unbounded_pos = True
								if blow_neg:
									unbounded_neg = True
								if not any(abs(_p - _ap) <= 1e-5 for _ap in asymptote_pts):
									asymptote_pts.append(_p)
		except Exception:
			pass

	candidates: list[tuple[float, float]] = []
	if has_explicit_bounds or mode in ("max", "min"):
		for pt in [b_low, b_high] + crit_points:
			if b_low - 1e-9 <= pt <= b_high + 1e-9:
				try:
					yv = func(pt)
					if math.isfinite(yv):
						candidates.append((pt, yv))
				except Exception:
					pass

	range_label = f"trên [{b_low:g}, {b_high:g}]" if (has_explicit_bounds or mode in ("max", "min")) else "trên ℝ"
	parts_spoken: list[str] = []
	parts_visual: list[str] = [f"Phân tích tối ưu hóa hàm số f({var_name}) = {expr_str} {range_label}:"]
	if sym_d:
		parts_spoken.append(f"Đạo hàm f'({var_name}) = {sym_d}")
		parts_visual.append(f"  • Đạo hàm bậc nhất: f'({var_name}) = {sym_d}")

	if maxima:
		m_strs = [f"{var_name} = {_format_number(x, prefer_fraction)}, y_CĐ = {_format_number(y, prefer_fraction)}" for x, y in maxima]
		parts_spoken.append("Đạt CỰC ĐẠI tại " + "; ".join(m_strs))
		m_reason = f"f''({var_name}) < 0" if max_all_d2 else f"f'({var_name}) đổi dấu + sang -"
		parts_visual.append(f"  • Điểm CỰC ĐẠI ({m_reason}): " + " | ".join(m_strs))
	if minima:
		min_strs = [f"{var_name} = {_format_number(x, prefer_fraction)}, y_CT = {_format_number(y, prefer_fraction)}" for x, y in minima]
		parts_spoken.append("Đạt CỰC TIỂU tại " + "; ".join(min_strs))
		min_reason = f"f''({var_name}) > 0" if min_all_d2 else f"f'({var_name}) đổi dấu - sang +"
		parts_visual.append(f"  • Điểm CỰC TIỂU ({min_reason}): " + " | ".join(min_strs))
	if inflections:
		inf_strs = [f"{var_name} = {_format_number(x, prefer_fraction)}, y = {_format_number(y, prefer_fraction)}" for x, y in inflections]
		parts_spoken.append("Điểm uốn / không đạt cực trị tại " + "; ".join(inf_strs))
		parts_visual.append(f"  • Điểm uốn / không đạt cực trị (f'({var_name}) không đổi dấu): " + " | ".join(inf_strs))

	clip_val = ""
	if (unbounded_pos or unbounded_neg) and (has_explicit_bounds or mode in ("max", "min")):
		ap_str = ", ".join(_format_number(p, prefer_fraction) for p in sorted(asymptote_pts))
		if mode == "max" and unbounded_pos:
			msg_ub = f"Hàm số không bị chặn trên trên [{b_low:g}, {b_high:g}] (có tiệm cận đứng tại {var_name} = {ap_str}, tiến tới +∞) nên KHÔNG TỒN TẠI GTLN hữu hạn"
			parts_spoken.insert(0, msg_ub)
			parts_visual.append(f"  • GTLN trên [{b_low:g}, {b_high:g}]: KHÔNG TỒN TẠI (tiến tới +∞ tại {var_name} = {ap_str})")
			clip_val = "+∞"
		elif mode == "min" and unbounded_neg:
			msg_ub = f"Hàm số không bị chặn dưới trên [{b_low:g}, {b_high:g}] (có tiệm cận đứng tại {var_name} = {ap_str}, tiến tới -∞) nên KHÔNG TỒN TẠI GTNN hữu hạn"
			parts_spoken.insert(0, msg_ub)
			parts_visual.append(f"  • GTNN trên [{b_low:g}, {b_high:g}]: KHÔNG TỒN TẠI (tiến tới -∞ tại {var_name} = {ap_str})")
			clip_val = "-∞"
		else:
			parts_visual.append(f"  • Cảnh báo gián đoạn: Hàm có tiệm cận đứng tại {var_name} = {ap_str} trong [{b_low:g}, {b_high:g}].")
			if unbounded_pos:
				parts_spoken.append(f"Hàm tiến tới +∞ tại {var_name} = {ap_str} (không có GTLN hữu hạn)")
				parts_visual.append(f"  • GTLN trên [{b_low:g}, {b_high:g}]: KHÔNG TỒN TẠI (+∞)")
			if unbounded_neg:
				parts_spoken.append(f"Hàm tiến tới -∞ tại {var_name} = {ap_str} (không có GTNN hữu hạn)")
				parts_visual.append(f"  • GTNN trên [{b_low:g}, {b_high:g}]: KHÔNG TỒN TẠI (-∞)")

	if candidates and (has_explicit_bounds or mode in ("max", "min")) and not ((mode == "max" and unbounded_pos) or (mode == "min" and unbounded_neg) or (mode == "opt" and unbounded_pos and unbounded_neg)):
		best_max = max(candidates, key=lambda item: item[1])
		best_min = min(candidates, key=lambda item: item[1])
		tol_tie = 1e-7 * max(1.0, abs(best_max[1]), abs(best_min[1]))
		max_xs: list[float] = []
		min_xs: list[float] = []
		for px, py in sorted(candidates, key=lambda item: item[0]):
			if abs(py - best_max[1]) <= tol_tie and not any(abs(px - ox) <= 1e-5 for ox in max_xs):
				max_xs.append(px)
			if abs(py - best_min[1]) <= tol_tie and not any(abs(px - ox) <= 1e-5 for ox in min_xs):
				min_xs.append(px)
		max_x_s = ", ".join(_format_number(x, prefer_fraction) for x in max_xs)
		max_y_s = _format_number(best_max[1], prefer_fraction)
		min_x_s = ", ".join(_format_number(x, prefer_fraction) for x in min_xs)
		min_y_s = _format_number(best_min[1], prefer_fraction)
		if mode == "max":
			parts_spoken.insert(
				0,
				f"Giá trị lớn nhất trên đoạn [{b_low:g}, {b_high:g}] là Max f({var_name}) = {max_y_s} tại {var_name} = {max_x_s}",
			)
			clip_val = _format_number(best_max[1], prefer_fraction=False)
		elif mode == "min":
			parts_spoken.insert(
				0,
				f"Giá trị nhỏ nhất trên đoạn [{b_low:g}, {b_high:g}] là Min f({var_name}) = {min_y_s} tại {var_name} = {min_x_s}",
			)
			clip_val = _format_number(best_min[1], prefer_fraction=False)
		else:
			parts_spoken.append(
				f"Trên đoạn [{b_low:g}, {b_high:g}]: GTLN = {max_y_s} (tại {var_name} = {max_x_s}), GTNN = {min_y_s} (tại {var_name} = {min_x_s})"
			)
		parts_visual.append(f"  • GTLN trên [{b_low:g}, {b_high:g}]: Max f({var_name}) = {max_y_s} tại {var_name} = {max_x_s}")
		parts_visual.append(f"  • GTNN trên [{b_low:g}, {b_high:g}]: Min f({var_name}) = {min_y_s} tại {var_name} = {min_x_s}")

	if not parts_spoken:
		ya, yb = func(b_low), func(b_high)
		parts_spoken.append(
			f"Hàm đơn điệu (không có điểm dừng). Tại {var_name} = {b_low:g} có y = {_format_number(ya, prefer_fraction)}; tại {var_name} = {b_high:g} có y = {_format_number(yb, prefer_fraction)}"
		)
		parts_visual.append(parts_spoken[-1])

	spoken = ". ".join(parts_spoken) + "."
	visual = "\n".join(parts_visual)
	if not clip_val:
		if maxima:
			clip_val = _format_number(maxima[0][1], prefer_fraction=False)
		elif minima:
			clip_val = _format_number(minima[0][1], prefer_fraction=False)
		else:
			clip_val = spoken
	return spoken, visual, clip_val


def _optimize_2d_function(
	expr_str: str,
	ans_val: float = 0.0,
	prefer_fraction: bool = True,
) -> tuple[str, str, str]:
	var1, var2 = _detect_two_var_names(expr_str)
	f2d, partials_fn = _build_2d_evaluator_and_partials(expr_str, var1=var1, var2=var2, ans_val=ans_val)

	seeds = [
		(float(ix), float(iy))
		for ix in (-20, -10, -5, -2, -1, 0, 1, 2, 5, 10, 20, 50)
		for iy in (-20, -10, -5, -2, -1, 0, 1, 2, 5, 10, 20, 50)
	] + [(0.5, 0.5), (1.5, 1.5), (2.5, 2.5), (-0.5, 0.5)]

	stationary_pts: list[tuple[float, float, float]] = []

	def _add_stationary(px: float, py: float) -> None:
		if not (math.isfinite(px) and math.isfinite(py)):
			return
		if abs(px) > 1e6 or abs(py) > 1e6:
			return
		try:
			fx0, fy0, fxx0, fxy0, fyy0 = partials_fn(px, py)
			g0 = math.hypot(fx0, fy0)
			d0 = abs(fxx0 * fyy0 - fxy0 * fxy0)
		except Exception:
			return
		# Nếu điểm rất gần số nguyên và điểm nguyên đó có gradient nhỏ hơn (xử lý điểm phẳng bậc cao như x^4+y^4), hút về điểm nguyên
		rpx, rpy = float(round(px)), float(round(py))
		if math.hypot(px - rpx, py - rpy) <= 2e-2:
			try:
				fxr, fyr, _, _, _ = partials_fn(rpx, rpy)
				gr = math.hypot(fxr, fyr)
				if math.isfinite(gr) and gr <= max(g0, 1e-10):
					px, py, g0 = rpx, rpy, gr
			except Exception:
				pass
		if abs(px) < 1e-8:
			px = 0.0
		if abs(py) < 1e-8:
			py = 0.0
		merge_tol = 2e-2 if d0 < 1e-4 else 1e-3
		for idx_e, (ex, ey, eg) in enumerate(stationary_pts):
			if math.hypot(ex - px, ey - py) <= merge_tol:
				if g0 < eg:
					stationary_pts[idx_e] = (px, py, g0)
				return
		stationary_pts.append((px, py, g0))

	for sx, sy in seeds:
		cx, cy = sx, sy
		for _ in range(35):
			try:
				fx, fy, fxx, fxy, fyy = partials_fn(cx, cy)
			except Exception:
				break
			grad_norm = math.hypot(fx, fy)
			if grad_norm <= 1e-8:
				_add_stationary(cx, cy)
				break
			det_h = fxx * fyy - fxy * fxy
			if abs(det_h) <= 1e-12:
				break
			dx = (fx * fyy - fy * fxy) / det_h
			dy = (fy * fxx - fx * fxy) / det_h
			step_len = math.hypot(dx, dy)
			scale = 1.0 if step_len <= 25.0 else (25.0 / step_len)
			cx -= scale * dx
			cy -= scale * dy
		else:
			try:
				fx, fy, _, _, _ = partials_fn(cx, cy)
				if math.hypot(fx, fy) <= 1e-6:
					_add_stationary(cx, cy)
			except Exception:
				pass

	stationary_pts.sort(key=lambda pt: (round(pt[0], 4), round(pt[1], 4)))

	if not stationary_pts:
		msg = f"Không tìm thấy điểm dừng thực (f'_{var1} = 0, f'_{var2} = 0) của hàm f({var1}, {var2}) = {expr_str}."
		return msg, msg, ""

	spoken_items: list[str] = []
	visual_lines: list[str] = [f"Phân tích cực trị hàm 2 biến z = f({var1}, {var2}) = {expr_str}:"]
	clip_items: list[str] = []

	for idx, (px, py, _g) in enumerate(stationary_pts, start=1):
		z_val = f2d(px, py)
		_, _, A, B, C = partials_fn(px, py)
		D = A * C - B * B
		px_s = _format_number(px, prefer_fraction)
		py_s = _format_number(py, prefer_fraction)
		z_s = _format_number(z_val, prefer_fraction)
		A_s = _format_number(A, prefer_fraction)
		B_s = _format_number(B, prefer_fraction)
		C_s = _format_number(C, prefer_fraction)
		D_s = _format_number(D, prefer_fraction)

		if D > 1e-6 and A < -1e-6:
			kind = "Đạt CỰC ĐẠI"
			reason = f"vì D = AC - B^2 = {D_s} > 0 và A = {A_s} < 0"
		elif D > 1e-6 and A > 1e-6:
			kind = "Đạt CỰC TIỂU"
			reason = f"vì D = AC - B^2 = {D_s} > 0 và A = {A_s} > 0"
		elif D < -1e-6:
			kind = "Điểm yên ngựa (KHÔNG đạt cực trị)"
			reason = f"vì D = AC - B^2 = {D_s} < 0"
		else:
			kind = "Trường hợp nghi ngờ (D = 0, cần xét thêm vi phân bậc cao)"
			reason = f"vì D = {D_s} ≈ 0"

		spoken_items.append(
			f"Điểm dừng M{idx}({var1} = {px_s}, {var2} = {py_s}): {kind} với z = {z_s} ({reason}, A = {A_s}, B = {B_s}, C = {C_s})"
		)
		visual_lines.append(
			f"  • Điểm dừng M{idx}({var1} = {px_s}; {var2} = {py_s}) ==> z = {z_s}:\n"
			f"    - Đạo hàm riêng cấp 2: A = f''_({var1}{var1}) = {A_s}, B = f''_({var1}{var2}) = {B_s}, C = f''_({var2}{var2}) = {C_s}\n"
			f"    - Định thức Hessian: D = A*C - B^2 = {D_s}\n"
			f"    - Kết luận: {kind} ({reason})"
		)
		clip_items.append(f"M{idx}({px_s}, {py_s}): z = {z_s} ({kind})")

	spoken = f"Tìm thấy {len(stationary_pts)} điểm dừng. " + ". ".join(spoken_items) + "."
	visual = "\n".join(visual_lines)
	return spoken, visual, "; ".join(clip_items)


def _optimize_lagrange_2d(
	f_expr: str,
	g_constraint: str,
	ans_val: float = 0.0,
	prefer_fraction: bool = True,
) -> tuple[str, str, str]:
	if "=" in g_constraint:
		lhs, rhs = g_constraint.split("=", 1)
		g_expr = f"({lhs.strip()}) - ({rhs.strip()})"
	else:
		g_expr = g_constraint.strip()

	var1, var2 = _detect_two_var_names(f_expr, g_expr)
	f2d, f_partials = _build_2d_evaluator_and_partials(f_expr, var1=var1, var2=var2, ans_val=ans_val)
	g2d, g_partials = _build_2d_evaluator_and_partials(g_expr, var1=var1, var2=var2, ans_val=ans_val)

	# Ước lượng tự động tỷ lệ bài toán từ ràng buộc g(x, y) = 0 để giải tốt cả ngân sách lớn (10^3..10^7)
	prob_scale = 1.0
	try:
		g0 = abs(g2d(0.0, 0.0))
		gx1, gy1, _, _, _ = g_partials(1.0, 1.0)
		gnorm = math.hypot(gx1, gy1)
		if math.isfinite(g0) and math.isfinite(gnorm) and gnorm > 1e-9 and g0 > 1e-6:
			prob_scale = max(1.0, min(1e8, g0 / gnorm))
	except Exception:
		prob_scale = 1.0

	base_coords = [0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0, -2.0, -5.0]
	if prob_scale > 30.0:
		scaled_coords = [prob_scale * m for m in (0.1, 0.25, 0.5, 1.0, 2.0, -0.5, -1.0)]
		seeds = [(sx, sy, 1.0) for sx in scaled_coords for sy in scaled_coords] + [
			(float(ix), float(iy), 1.0) for ix in (1, 10, -2) for iy in (1, 10, -2)
		]
	else:
		seeds = [(float(ix), float(iy), 1.0) for ix in base_coords for iy in base_coords]
	solutions: list[tuple[float, float, float]] = []
	max_step = max(20.0, 0.5 * prob_scale)
	conv_tol = max(1e-7, 1e-9 * prob_scale)

	def _sys_lagrange(x: float, y: float, lam: float) -> tuple[float, float, float]:
		fx, fy, _, _, _ = f_partials(x, y)
		gx, gy, _, _, _ = g_partials(x, y)
		gv = g2d(x, y)
		return (fx - lam * gx, fy - lam * gy, gv)

	for sx, sy, slam in seeds:
		cx, cy, clam = sx, sy, slam
		for _ in range(50):
			try:
				r1, r2, r3 = _sys_lagrange(cx, cy, clam)
			except Exception:
				break
			err_norm = math.sqrt(r1 * r1 + r2 * r2 + r3 * r3)
			if abs(r1) <= 1e-8 and abs(r2) <= 1e-8 and abs(r3) <= max(1e-7, 1e-9 * prob_scale):
				if abs(cx) < 1e-8:
					cx = 0.0
				if abs(cy) < 1e-8:
					cy = 0.0
				if abs(cx - round(cx)) < 1e-5 * max(1.0, abs(cx)):
					try:
						rr = _sys_lagrange(float(round(cx)), cy, clam)
						if math.sqrt(rr[0]**2 + rr[1]**2 + rr[2]**2) <= err_norm + conv_tol:
							cx = float(round(cx))
					except Exception:
						pass
				if abs(cy - round(cy)) < 1e-5 * max(1.0, abs(cy)):
					try:
						rr = _sys_lagrange(cx, float(round(cy)), clam)
						if math.sqrt(rr[0]**2 + rr[1]**2 + rr[2]**2) <= err_norm + conv_tol:
							cy = float(round(cy))
					except Exception:
						pass
				if not any(math.hypot(ex - cx, ey - cy) <= max(1e-3, 1e-4 * prob_scale) for ex, ey, _ in solutions):
					solutions.append((cx, cy, clam))
				break
			eps_x = max(1e-5, abs(cx) * 1e-6)
			eps_y = max(1e-5, abs(cy) * 1e-6)
			eps_l = max(1e-5, abs(clam) * 1e-6)
			try:
				rx1, rx2, rx3 = _sys_lagrange(cx + eps_x, cy, clam)
				ry1, ry2, ry3 = _sys_lagrange(cx, cy + eps_y, clam)
				rl1, rl2, rl3 = _sys_lagrange(cx, cy, clam + eps_l)
			except Exception:
				break
			j_mat = [
				[(rx1 - r1) / eps_x, (ry1 - r1) / eps_y, (rl1 - r1) / eps_l, -r1],
				[(rx2 - r2) / eps_x, (ry2 - r2) / eps_y, (rl2 - r2) / eps_l, -r2],
				[(rx3 - r3) / eps_x, (ry3 - r3) / eps_y, (rl3 - r3) / eps_l, -r3],
			]
			delta = _solve_float_linear_system(j_mat)
			if delta is None:
				break
			dx, dy, dlam = delta
			step = math.sqrt(dx * dx + dy * dy + dlam * dlam)
			scale = 1.0 if step <= max_step else (max_step / step)
			cx += scale * dx
			cy += scale * dy
			clam += scale * dlam

	if not solutions:
		msg = f"Không tìm thấy điểm dừng Lagrange thực cho hàm f({var1},{var2}) = {f_expr} với ràng buộc {g_constraint}."
		return msg, msg, ""

	spoken_parts: list[str] = []
	visual_lines: list[str] = [
		"Cực trị có điều kiện (Nhân tử Lagrange):",
		f"  • Hàm mục tiêu: f({var1}, {var2}) = {f_expr}",
		f"  • Điều kiện ràng buộc: {g_constraint}",
	]
	for idx, (px, py, plam) in enumerate(solutions, start=1):
		zv = f2d(px, py)
		_, _, fxx, fxy, fyy = f_partials(px, py)
		gx, gy, gxx, gxy, gyy = g_partials(px, py)
		lxx = fxx - plam * gxx
		lxy = fxy - plam * gxy
		lyy = fyy - plam * gyy
		det_hb = 2.0 * lxy * gx * gy - lxx * (gy * gy) - lyy * (gx * gx)
		if det_hb > 1e-6:
			kind = "Đạt CỰC ĐẠI có điều kiện"
		elif det_hb < -1e-6:
			kind = "Đạt CỰC TIỂU có điều kiện"
		else:
			kind = "Điểm dừng có điều kiện"
		px_s = _format_number(px, prefer_fraction)
		py_s = _format_number(py, prefer_fraction)
		lam_s = _format_number(plam, prefer_fraction)
		z_s = _format_number(zv, prefer_fraction)
		hb_s = _format_number(det_hb, prefer_fraction)
		spoken_parts.append(
			f"Điểm M{idx}({var1} = {px_s}, {var2} = {py_s}, λ = {lam_s}): {kind} với giá trị f = {z_s} (Định thức Hessian có viền = {hb_s})"
		)
		visual_lines.append(
			f"  • Điểm dừng M{idx}({var1} = {px_s}, {var2} = {py_s}, λ = {lam_s}):\n"
			f"    - Giá trị hàm mục tiêu: f({var1}, {var2}) = {z_s}\n"
			f"    - Định thức Hessian có viền |H_bar| = {hb_s} ==> {kind}"
		)

	spoken = ". ".join(spoken_parts) + "."
	visual = "\n".join(visual_lines)
	first_z = _format_number(f2d(solutions[0][0], solutions[0][1]), prefer_fraction=False)
	return spoken, visual, first_z


def _solve_float_linear_system(aug: list[list[float]]) -> list[float] | None:
	n = len(aug)
	if n == 0 or len(aug[0]) != n + 1:
		return None
	a = [row[:] for row in aug]
	for i in range(n):
		piv = max(range(i, n), key=lambda r: abs(a[r][i]))
		if abs(a[piv][i]) <= 1e-13:
			return None
		if piv != i:
			a[i], a[piv] = a[piv], a[i]
		pv = a[i][i]
		for c in range(i, n + 1):
			a[i][c] /= pv
		for r in range(n):
			if r != i and abs(a[r][i]) > 0:
				fac = a[r][i]
				for c in range(i, n + 1):
					a[r][c] -= fac * a[i][c]
	return [a[i][n] for i in range(n)]


# ---------------------------------------------------------------------------
# 7. Bộ Giải Chuyên Sâu Kinh Tế Vi Mô (MIE0011) & Kinh Tế Vĩ Mô
# ---------------------------------------------------------------------------
def _extract_poly_times_var(expr_str: str, var_name: str = "Q", ans_val: float = 0.0) -> list[Fraction] | None:
	"""Trích xuất đa thức TC(Q) = Q * AC(Q) ngay cả khi AC(Q) chứa số hạng FC/Q."""
	direct = _extract_exact_poly_coeffs(f"({expr_str}) * ({var_name})", var_name=var_name, ans_val=ans_val)
	if direct is not None:
		return direct
	# Phân tách biểu thức AC(Q) theo các hạng tử cộng/trừ cấp cao nhất hoặc nội suy đa thức bậc <= 5
	try:
		xs = [1, 2, 3, 4, 5, 6]
		ys: list[Fraction] = []
		for xv in xs:
			val = _safe_eval_expr(expr_str, {var_name: float(xv), "Q": float(xv), "x": float(xv), "Ans": ans_val}) * float(xv)
			fr = _to_exact_fraction(val)
			if fr is None:
				return None
			ys.append(fr)
		# Nội suy Newton với bước h = 1 trên điểm x = 1..6
		diffs = [ys[:]]
		for level in range(1, len(xs)):
			prev_d = diffs[-1]
			diffs.append([prev_d[i + 1] - prev_d[i] for i in range(len(prev_d) - 1)])
		# Nếu sai phân cấp 5 khác 0 thì không phải đa thức bậc <= 4
		if diffs[-1][0] != 0:
			return None
		# Khai triển đa thức Newton quanh x = 1: P(Q) = sum_{k=0}^4 (diffs[k][0] / k!) * (Q - 1)(Q - 2)...(Q - k)
		poly_res = [Fraction(0)]
		binom_prod = [Fraction(1)]  # (Q - 1)...(Q - k)
		fact_k = Fraction(1)
		for k in range(len(xs) - 1):
			if k > 0:
				fact_k *= Fraction(k)
				# Nhân binom_prod với (Q - k)
				nxt_prod = [Fraction(0)] * (len(binom_prod) + 1)
				for idx_b, cb in enumerate(binom_prod):
					nxt_prod[idx_b] += cb * Fraction(-k)
					nxt_prod[idx_b + 1] += cb
				binom_prod = nxt_prod
			coeff_k = diffs[k][0] / fact_k
			if coeff_k != 0:
				while len(poly_res) < len(binom_prod):
					poly_res.append(Fraction(0))
				for idx_b, cb in enumerate(binom_prod):
					poly_res[idx_b] += coeff_k * cb
		poly_res = _poly_trim(poly_res)
		# Kiểm chứng lại tại Q = 7 và Q = 10
		for test_q in (7, 10):
			expected = _safe_eval_expr(expr_str, {var_name: float(test_q), "Q": float(test_q), "x": float(test_q), "Ans": ans_val}) * float(test_q)
			actual = float(sum(poly_res[i] * (Fraction(test_q) ** i) for i in range(len(poly_res))))
			if abs(expected - actual) > 1e-7:
				return None
		return poly_res
	except Exception:
		return None


def _solve_nonlinear_micro_market(
	qd_expr_P: str | None,
	qs_expr_P: str | None,
	pd_expr_Q: str | None,
	ps_expr_Q: str | None,
	ans_val: float = 0.0,
	prefer_fraction: bool = True,
) -> tuple[str, str, str]:
	"""Giải cân bằng thị trường Cung - Cầu phi tuyến (bậc >= 2 hoặc hàm bất kỳ theo P hoặc Q)."""
	if qd_expr_P is not None and qs_expr_P is not None:
		f_qd = lambda p: _safe_eval_expr(qd_expr_P, {"P": p, "p": p, "Ans": ans_val})
		f_qs = lambda p: _safe_eval_expr(qs_expr_P, {"P": p, "p": p, "Ans": ans_val})
		roots_p = [r for r in _find_real_roots_smart(lambda p: f_qd(p) - f_qs(p), low=0.0, high=10000.0) if r >= 0 and f_qd(r) >= -1e-7]
		if not roots_p:
			raise ValueError("Không tìm thấy mức giá cân bằng dương P* > 0 cho hệ cung cầu phi tuyến.")
		p_star = roots_p[0]
		q_star = f_qd(p_star)
		tr_star = p_star * q_star
		d_qd = _numerical_derivative(f_qd, p_star, 1)
		d_qs = _numerical_derivative(f_qs, p_star, 1)
		ed = d_qd * (p_star / q_star) if q_star > 0 else 0.0
		es = d_qs * (p_star / q_star) if q_star > 0 else 0.0
		# Tìm giá chặn P_max của cầu (Qd(P_max) = 0) và P_min của cung (Qs(P_min) = 0)
		p_max_roots = [r for r in _find_real_roots_smart(f_qd, low=p_star, high=max(1000.0, p_star * 20.0)) if r >= p_star]
		p_min_roots = [r for r in _find_real_roots_smart(f_qs, low=0.0, high=max(1.0, p_star)) if 0.0 <= r <= p_star]
		p_max = min(p_max_roots) if p_max_roots else p_star * 3.0
		p_min = max(p_min_roots) if p_min_roots else 0.0
		cs = _adaptive_definite_integral(f_qd, p_star, p_max) if p_max > p_star else 0.0
		ps = _adaptive_definite_integral(f_qs, p_min, p_star) if p_star > p_min else 0.0
		nw = cs + ps
	elif pd_expr_Q is not None and ps_expr_Q is not None:
		f_pd = lambda q: _safe_eval_expr(pd_expr_Q, {"Q": q, "q": q, "Ans": ans_val})
		f_ps = lambda q: _safe_eval_expr(ps_expr_Q, {"Q": q, "q": q, "Ans": ans_val})
		roots_q = [r for r in _find_real_roots_smart(lambda q: f_pd(q) - f_ps(q), low=0.0, high=10000.0) if r >= 0 and f_pd(r) >= -1e-7]
		if not roots_q:
			raise ValueError("Không tìm thấy sản lượng cân bằng dương Q* > 0 cho hệ cung cầu phi tuyến.")
		q_star = roots_q[0]
		p_star = f_pd(q_star)
		tr_star = p_star * q_star
		dpd = _numerical_derivative(f_pd, q_star, 1)
		dps = _numerical_derivative(f_ps, q_star, 1)
		ed = (1.0 / dpd) * (p_star / q_star) if (abs(dpd) > 1e-12 and q_star > 0) else 0.0
		es = (1.0 / dps) * (p_star / q_star) if (abs(dps) > 1e-12 and q_star > 0) else 0.0
		cs = _adaptive_definite_integral(lambda q: f_pd(q) - p_star, 0.0, q_star) if q_star > 0 else 0.0
		ps = _adaptive_definite_integral(lambda q: p_star - f_ps(q), 0.0, q_star) if q_star > 0 else 0.0
		nw = cs + ps
	else:
		raise ValueError("Với hệ cung cầu phi tuyến, hãy nhập cùng theo biến P (Qd, Qs) hoặc cùng theo biến Q (Pd, Ps).")

	p_s = _format_number(p_star, prefer_fraction)
	q_s = _format_number(q_star, prefer_fraction)
	tr_s = _format_number(tr_star, prefer_fraction)
	ed_s = _format_number(ed, prefer_fraction)
	es_s = _format_number(es, prefer_fraction)
	cs_s = _format_number(cs, prefer_fraction)
	ps_s = _format_number(ps, prefer_fraction)
	nw_s = _format_number(nw, prefer_fraction)
	spoken = (
		f"Cân bằng thị trường (phi tuyến): Giá P* = {p_s}, Sản lượng Q* = {q_s}, Tổng doanh thu TR = {tr_s}. "
		f"Hệ số co giãn tại cân bằng: E_d = {ed_s}, E_s = {es_s}. "
		f"Thặng dư tiêu dùng CS = {cs_s}, Thặng dư sản xuất PS = {ps_s}, Tổng phúc lợi xã hội NW = {nw_s}."
	)
	visual = (
		f"Phân tích Cân bằng Thị trường Cung – Cầu Phi tuyến:\n"
		f"  • Điểm cân bằng : P* = {p_s} | Q* = {q_s} | Tổng doanh thu TR* = {tr_s}\n"
		f"  • Hệ số co giãn : E_d = {ed_s} | E_s = {es_s}\n"
		f"  • Thặng dư tiêu dùng (CS) = {cs_s}\n"
		f"  • Thặng dư sản xuất (PS)  = {ps_s}\n"
		f"  • Tổng phúc lợi xã hội (NW = CS + PS) = {nw_s}"
	)
	return spoken, visual, f"P*={p_s}, Q*={q_s}"


def _solve_micro_market(inner: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	"""
	Giải bài toán Cân bằng thị trường Cung - Cầu, Co giãn, Thặng dư tiêu dùng CS, Thặng dư sản xuất PS,
	Phúc lợi xã hội W = CS + PS, Thuế t / Trợ cấp sub, Giá trần Pc / Giá sàn Pf & Tổn thất vô ích DWL:
	Cú pháp: market(Qd = 100 - 2*P; Qs = -20 + 4*P; [t = 6 | sub = 6 | Pc = 15 | Pf = 25])
	hoặc: market(Pd = 50 - 0.5*Q; Ps = 5 + 0.25*Q; [t = 6])
	Hỗ trợ cả cung cầu bậc nhất và cung cầu phi tuyến bậc cao.
	"""
	parts = [p.strip() for p in re.split(r"[;,\r\n]+", inner.strip()) if p.strip()]
	if len(parts) < 2:
		raise ValueError("Cú pháp cân bằng cung cầu: market(Qd = 100 - 2*P; Qs = -20 + 4*P; [t = thuế]).")

	qd_P: list[Fraction] | None = None
	qs_P: list[Fraction] | None = None
	pd_Q: list[Fraction] | None = None
	ps_Q: list[Fraction] | None = None
	raw_qd_P: str | None = None
	raw_qs_P: str | None = None
	raw_pd_Q: str | None = None
	raw_ps_Q: str | None = None
	tax_t = Fraction(0)
	p_ceil: Fraction | None = None
	p_floor: Fraction | None = None

	for item in parts:
		if "=" in item:
			k, v = item.split("=", 1)
			k_low = k.strip().lower()
			v_str = re.sub(r"\bp\b", "P", re.sub(r"\bq\b", "Q", v.strip()))
			if k_low in ("t", "tax", "thue"):
				tax_t = _parse_number_or_fraction(v_str, ans_val=ans_val)
				continue
			if k_low in ("sub", "subsidy", "trocap"):
				tax_t = -_parse_number_or_fraction(v_str, ans_val=ans_val)
				continue
			if k_low in ("pc", "pmax", "p_max", "p_c", "giatran", "ceiling"):
				p_ceil = _parse_number_or_fraction(v_str, ans_val=ans_val)
				continue
			if k_low in ("pf", "pmin", "p_min", "p_f", "giasan", "floor"):
				p_floor = _parse_number_or_fraction(v_str, ans_val=ans_val)
				continue
			c_P = _extract_exact_poly_coeffs(v_str, var_name="P", ans_val=ans_val)
			c_Q = _extract_exact_poly_coeffs(v_str, var_name="Q", ans_val=ans_val)
			if k_low in ("qd", "d", "q_d"):
				raw_qd_P = v_str
				if c_P is not None and _poly_deg(c_P) == 1:
					qd_P = c_P
				elif c_Q is not None and _poly_deg(c_Q) == 1:
					pd_Q = c_Q
			elif k_low in ("qs", "s", "q_s"):
				raw_qs_P = v_str
				if c_P is not None and _poly_deg(c_P) == 1:
					qs_P = c_P
				elif c_Q is not None and _poly_deg(c_Q) == 1:
					ps_Q = c_Q
			elif k_low in ("pd", "p_d"):
				raw_pd_Q = v_str
				if c_Q is not None and _poly_deg(c_Q) == 1:
					pd_Q = c_Q
				elif c_P is not None and _poly_deg(c_P) == 1:
					qd_P = c_P
			elif k_low in ("ps", "p_s"):
				raw_ps_Q = v_str
				if c_Q is not None and _poly_deg(c_Q) == 1:
					ps_Q = c_Q
				elif c_P is not None and _poly_deg(c_P) == 1:
					qs_P = c_P
		else:
			item_norm = re.sub(r"\bp\b", "P", re.sub(r"\bq\b", "Q", item))
			c_P = _extract_exact_poly_coeffs(item_norm, var_name="P", ans_val=ans_val)
			c_Q = _extract_exact_poly_coeffs(item_norm, var_name="Q", ans_val=ans_val)
			if c_P is not None and _poly_deg(c_P) == 1:
				if c_P[1] < 0 and qd_P is None:
					qd_P = c_P
					raw_qd_P = item_norm
				elif qs_P is None:
					qs_P = c_P
					raw_qs_P = item_norm
			elif c_Q is not None and _poly_deg(c_Q) == 1:
				if c_Q[1] < 0 and pd_Q is None:
					pd_Q = c_Q
					raw_pd_Q = item_norm
				elif ps_Q is None:
					ps_Q = c_Q
					raw_ps_Q = item_norm
			elif re.search(r"\bQ\b", item_norm):
				if raw_pd_Q is None:
					raw_pd_Q = item_norm
				elif raw_ps_Q is None:
					raw_ps_Q = item_norm
			elif re.search(r"\bP\b", item_norm):
				if raw_qd_P is None:
					raw_qd_P = item_norm
				elif raw_qs_P is None:
					raw_qs_P = item_norm
			else:
				tax_t = _parse_number_or_fraction(item, ans_val=ans_val)

	# Chuyển đổi đồng nhất giữa hàm thuận Q(P) và hàm ngược P(Q):
	if qd_P is not None and pd_Q is None:
		a_d, b_d = qd_P[0], qd_P[1]
		pd_Q = [-a_d / b_d, Fraction(1) / b_d]
	elif pd_Q is not None and qd_P is None:
		alpha_d, beta_d = pd_Q[0], pd_Q[1]
		qd_P = [-alpha_d / beta_d, Fraction(1) / beta_d]

	if qs_P is not None and ps_Q is None:
		a_s, b_s = qs_P[0], qs_P[1]
		ps_Q = [-a_s / b_s, Fraction(1) / b_s]
	elif ps_Q is not None and qs_P is None:
		alpha_s, beta_s = ps_Q[0], ps_Q[1]
		qs_P = [-alpha_s / beta_s, Fraction(1) / beta_s]

	if qd_P is None or qs_P is None or pd_Q is None or ps_Q is None:
		if (raw_qd_P and raw_qs_P) or (raw_pd_Q and raw_ps_Q):
			return _solve_nonlinear_micro_market(raw_qd_P, raw_qs_P, raw_pd_Q, raw_ps_Q, ans_val=ans_val, prefer_fraction=prefer_fraction)
		raise ValueError("Hãy nhập 1 hàm cầu (Qd hoặc Pd) và 1 hàm cung (Qs hoặc Ps) theo P hoặc Q.")

	# Cân bằng trước thuế: Pd(Q) = Ps(Q) <=> pd_Q[0] + pd_Q[1]*Q = ps_Q[0] + ps_Q[1]*Q
	denom_q = pd_Q[1] - ps_Q[1]
	if denom_q == 0:
		raise ValueError("Đường cung và đường cầu song song, không có điểm cân bằng.")
	q_star = (ps_Q[0] - pd_Q[0]) / denom_q
	p_star = pd_Q[0] + pd_Q[1] * q_star
	tr_star = p_star * q_star

	# Hệ số co giãn tại điểm cân bằng: Ed = Qd'(P*) * P* / Q*, Es = Qs'(P*) * P* / Q*
	ed = qd_P[1] * (p_star / q_star) if q_star != 0 else Fraction(0)
	es = qs_P[1] * (p_star / q_star) if q_star != 0 else Fraction(0)

	# Giá chặn của cầu P_max = pd_Q[0], Giá chặn của cung P_min = max(0, ps_Q[0])
	p_max_d = pd_Q[0]
	p_min_s = ps_Q[0]
	cs = Fraction(1, 2) * (p_max_d - p_star) * q_star
	ps = Fraction(1, 2) * (p_star - p_min_s) * q_star if p_min_s >= 0 else Fraction(0)
	if p_min_s < 0:
		q_s0 = qs_P[0]
		ps = Fraction(1, 2) * (q_s0 + q_star) * p_star
	nw = cs + ps

	p_s = _format_number(p_star, prefer_fraction)
	q_s = _format_number(q_star, prefer_fraction)
	tr_s = _format_number(tr_star, prefer_fraction)
	ed_s = _format_number(ed, prefer_fraction)
	es_s = _format_number(es, prefer_fraction)
	cs_s = _format_number(cs, prefer_fraction)
	ps_s = _format_number(ps, prefer_fraction)
	nw_s = _format_number(nw, prefer_fraction)

	spoken = (
		f"Cân bằng thị trường: Giá P* = {p_s}, Sản lượng Q* = {q_s}, Tổng doanh thu TR = {tr_s}. "
		f"Hệ số co giãn tại cân bằng: E_d = {ed_s}, E_s = {es_s}. "
		f"Thặng dư tiêu dùng CS = {cs_s}, Thặng dư sản xuất PS = {ps_s}, Tổng phúc lợi xã hội NW = {nw_s}."
	)
	visual = (
		f"Phân tích Cân bằng Thị trường Cung – Cầu (Kinh tế Vi mô):\n"
		f"  • Hàm cầu thuận : Qd = {_format_poly_coeffs(qd_P, 'P')}  <=>  Hàm cầu ngược : Pd = {_format_poly_coeffs(pd_Q, 'Q')}\n"
		f"  • Hàm cung thuận: Qs = {_format_poly_coeffs(qs_P, 'P')}  <=>  Hàm cung ngược: Ps = {_format_poly_coeffs(ps_Q, 'Q')}\n"
		f"  • Điểm cân bằng : P* = {p_s} | Q* = {q_s} | Tổng doanh thu TR* = P* × Q* = {tr_s}\n"
		f"  • Hệ số co giãn : E_d = {ed_s} | E_s = {es_s}\n"
		f"  • Thặng dư tiêu dùng (CS) = {cs_s}\n"
		f"  • Thặng dư sản xuất (PS)  = {ps_s}\n"
		f"  • Tổng phúc lợi xã hội (NW = CS + PS) = {nw_s}"
	)

	if tax_t != 0:
		q_tax_raw = (ps_Q[0] + tax_t - pd_Q[0]) / denom_q
		if tax_t > 0 and q_tax_raw <= 0:
			q_tax = Fraction(0)
			gov_rev = Fraction(0)
			cs_after = Fraction(0)
			ps_after = Fraction(0)
			dwl = nw
			tax_spoken = (
				f" Khi đánh thuế t = {_format_number(tax_t, prefer_fraction)}/sp: "
				f"CẢNH BÁO thuế vượt mức cấm đoán (lớn hơn chênh lệch giá chặn Pd_max - Ps_min), thị trường đóng băng nên sản lượng Q_t = 0, "
				f"Tổng tiền thuế T = 0, Tổn thất vô ích DWL = {_format_number(dwl, prefer_fraction)} (mất toàn bộ phúc lợi xã hội)."
			)
			spoken += tax_spoken
			visual += (
				f"\n\nPhân tích Tác động của Thuế đơn vị (t = {_format_number(tax_t, prefer_fraction)}/đvsp):\n"
				f"  • CẢNH BÁO: Mức thuế vượt ngưỡng cấm đoán ==> Thị trường đóng băng (không có giao dịch)\n"
				f"  • Sản lượng cân bằng sau thuế : Q_t = 0\n"
				f"  • Tổng doanh thu thuế Chính phủ: T = 0\n"
				f"  • Thặng dư sau thuế           : CS' = 0 | PS' = 0\n"
				f"  • Tổn thất vô ích (Deadweight Loss): DWL = NW = {_format_number(dwl, prefer_fraction)}"
			)
		else:
			q_tax = q_tax_raw
			pd_tax = pd_Q[0] + pd_Q[1] * q_tax
			ps_tax = ps_Q[0] + ps_Q[1] * q_tax
			td_unit = pd_tax - p_star
			ts_unit = p_star - ps_tax
			gov_rev = tax_t * q_tax
			dwl = Fraction(1, 2) * tax_t * (q_star - q_tax)
			cs_after = Fraction(1, 2) * (p_max_d - pd_tax) * q_tax
			ps_after = Fraction(1, 2) * (ps_tax - p_min_s) * q_tax if p_min_s >= 0 else Fraction(1, 2) * (qs_P[0] + q_tax) * ps_tax

			tax_spoken = (
				f" Khi đánh thuế t = {_format_number(tax_t, prefer_fraction)}/sp: "
				f"Sản lượng mới Q_t = {_format_number(q_tax, prefer_fraction)}, "
				f"Giá người mua trả P_d = {_format_number(pd_tax, prefer_fraction)} (chịu thuế t_d = {_format_number(td_unit, prefer_fraction)}/sp), "
				f"Giá người bán nhận P_s = {_format_number(ps_tax, prefer_fraction)} (chịu thuế t_s = {_format_number(ts_unit, prefer_fraction)}/sp), "
				f"Tổng tiền thuế T = {_format_number(gov_rev, prefer_fraction)}, Tổn thất vô ích DWL = {_format_number(dwl, prefer_fraction)}."
			)
			spoken += tax_spoken
			visual += (
				f"\n\nPhân tích Tác động của Thuế đơn vị (t = {_format_number(tax_t, prefer_fraction)}/đvsp):\n"
				f"  • Sản lượng cân bằng sau thuế : Q_t = {_format_number(q_tax, prefer_fraction)}\n"
				f"  • Giá người tiêu dùng trả     : P_d = {_format_number(pd_tax, prefer_fraction)}  ==>  Gánh nặng thuế người mua t_d = {_format_number(td_unit, prefer_fraction)}/sp (Tổng TD = {_format_number(td_unit * q_tax, prefer_fraction)})\n"
				f"  • Giá nhà sản xuất nhận       : P_s = {_format_number(ps_tax, prefer_fraction)}  ==>  Gánh nặng thuế người bán t_s = {_format_number(ts_unit, prefer_fraction)}/sp (Tổng TS = {_format_number(ts_unit * q_tax, prefer_fraction)})\n"
				f"  • Tổng doanh thu thuế Chính phủ: T = t × Q_t = {_format_number(gov_rev, prefer_fraction)}\n"
				f"  • Thặng dư sau thuế           : CS' = {_format_number(cs_after, prefer_fraction)} | PS' = {_format_number(ps_after, prefer_fraction)}\n"
				f"  • Tổn thất vô ích (Deadweight Loss): DWL = 1/2 × t × (Q* - Q_t) = {_format_number(dwl, prefer_fraction)}"
			)

	if p_ceil is not None:
		if p_ceil >= p_star:
			c_msg = f" Với giá trần Pc = {_format_number(p_ceil, prefer_fraction)} >= P* = {p_s}: Giá trần không có hiệu lực ràng buộc, thị trường giữ nguyên cân bằng P* = {p_s}, Q* = {q_s}."
			spoken += c_msg
			visual += f"\n\nPhân tích Giá trần (Pc = {_format_number(p_ceil, prefer_fraction)}):\n  •{c_msg}"
		else:
			qd_c = max(Fraction(0), qd_P[0] + qd_P[1] * p_ceil)
			qs_c = max(Fraction(0), qs_P[0] + qs_P[1] * p_ceil)
			shortage = qd_c - qs_c
			pd_at_qsc = pd_Q[0] + pd_Q[1] * qs_c
			dwl_c = Fraction(1, 2) * (pd_at_qsc - p_ceil) * (q_star - qs_c)
			c_msg = (
				f" Với giá trần Pc = {_format_number(p_ceil, prefer_fraction)} < P*: "
				f"Lượng cầu Qd = {_format_number(qd_c, prefer_fraction)}, Lượng cung giao dịch Qs = {_format_number(qs_c, prefer_fraction)}, "
				f"Thiếu hụt hàng hóa ΔQ = {_format_number(shortage, prefer_fraction)}, Tổn thất vô ích DWL = {_format_number(dwl_c, prefer_fraction)}."
			)
			spoken += c_msg
			visual += f"\n\nPhân tích Giá trần (Pc = {_format_number(p_ceil, prefer_fraction)}):\n  •{c_msg}"

	if p_floor is not None:
		if p_floor <= p_star:
			f_msg = f" Với giá sàn Pf = {_format_number(p_floor, prefer_fraction)} <= P* = {p_s}: Giá sàn không có hiệu lực ràng buộc, thị trường giữ nguyên cân bằng P* = {p_s}, Q* = {q_s}."
			spoken += f_msg
			visual += f"\n\nPhân tích Giá sàn (Pf = {_format_number(p_floor, prefer_fraction)}):\n  •{f_msg}"
		else:
			qd_f = max(Fraction(0), qd_P[0] + qd_P[1] * p_floor)
			qs_f = max(Fraction(0), qs_P[0] + qs_P[1] * p_floor)
			surplus = qs_f - qd_f
			ps_at_qdf = ps_Q[0] + ps_Q[1] * qd_f
			dwl_f = Fraction(1, 2) * (p_floor - ps_at_qdf) * (q_star - qd_f)
			gov_buy = surplus * p_floor
			f_msg = (
				f" Với giá sàn Pf = {_format_number(p_floor, prefer_fraction)} > P*: "
				f"Lượng cầu giao dịch Qd = {_format_number(qd_f, prefer_fraction)}, Lượng cung Qs = {_format_number(qs_f, prefer_fraction)}, "
				f"Dư thừa hàng hóa ΔQ = {_format_number(surplus, prefer_fraction)}, Tổn thất vô ích DWL = {_format_number(dwl_f, prefer_fraction)} "
				f"(Nếu Chính phủ mua hết lượng dư thừa thì chi phí = {_format_number(gov_buy, prefer_fraction)})."
			)
			spoken += f_msg
			visual += f"\n\nPhân tích Giá sàn (Pf = {_format_number(p_floor, prefer_fraction)}):\n  •{f_msg}"

	return spoken, visual, f"P*={_format_fraction_cell(p_star, prefer_fraction)}, Q*={_format_fraction_cell(q_star, prefer_fraction)}"


def _solve_micro_firm(inner: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	"""
	Tối ưu hóa hành vi Doanh nghiệp (Kinh tế Vi mô MIE0011):
	Cú pháp: firm(P = 120 - 2*Q; TC = Q^2 + 20*Q + 100)
	hoặc: firm(TR = 120*Q - 2*Q^2; TC = Q^2 + 20*Q + 100)
	"""
	parts = [p.strip() for p in re.split(r"[;,\r\n]+", inner.strip()) if p.strip()]
	if len(parts) < 2:
		raise ValueError("Cú pháp bài toán doanh nghiệp: firm(P = 120 - 2*Q; TC = Q^2 + 20*Q + 100).")

	p_poly: list[Fraction] | None = None
	tr_poly: list[Fraction] | None = None
	mr_in_poly: list[Fraction] | None = None
	tc_poly: list[Fraction] | None = None
	vc_in_poly: list[Fraction] | None = None
	avc_in_poly: list[Fraction] | None = None
	mc_in_poly: list[Fraction] | None = None
	ac_in_str: str | None = None
	fc_in_val: Fraction = Fraction(0)

	for idx, item in enumerate(parts):
		if "=" in item:
			k, v = item.split("=", 1)
			k_low = k.strip().lower()
			v_str = re.sub(r"\bp\b", "P", re.sub(r"\bq\b", "Q", v.strip()))
			c_Q = _extract_exact_poly_coeffs(v_str, var_name="Q", ans_val=ans_val)
			if c_Q is None:
				c_Q = _extract_exact_poly_coeffs(v_str, var_name="x", ans_val=ans_val)
			if k_low in ("p", "pd", "gia"):
				p_poly = c_Q
			elif k_low in ("tr", "doanhthu"):
				tr_poly = c_Q
			elif k_low in ("mr", "doanhthubien"):
				mr_in_poly = c_Q
			elif k_low in ("tc", "c", "chiphi"):
				tc_poly = c_Q
			elif k_low in ("vc", "tvc", "chiphbiendoi"):
				vc_in_poly = c_Q
			elif k_low in ("avc",):
				avc_in_poly = c_Q
			elif k_low in ("mc", "chiphibien"):
				mc_in_poly = c_Q
			elif k_low in ("ac", "atc", "chiphibinhquan"):
				ac_in_str = v_str
				if c_Q is not None:
					tc_poly = [Fraction(0)] + list(c_Q)
			elif k_low in ("fc", "tfc", "chiphicodinh"):
				fc_in_val = _parse_number_or_fraction(v_str, ans_val=ans_val)
			elif k_low in ("qd", "q"):
				# Nếu người dùng nhập Qd = a - b*P, đảo ngược sang P(Q)
				c_P = _extract_exact_poly_coeffs(v_str, var_name="P", ans_val=ans_val)
				if c_P is not None and _poly_deg(c_P) == 1:
					p_poly = [-c_P[0] / c_P[1], Fraction(1) / c_P[1]]
		else:
			item_norm = re.sub(r"\bp\b", "P", re.sub(r"\bq\b", "Q", item))
			c_Q = _extract_exact_poly_coeffs(item_norm, var_name="Q", ans_val=ans_val)
			if c_Q is None:
				c_Q = _extract_exact_poly_coeffs(item_norm, var_name="x", ans_val=ans_val)
			if idx == 0:
				p_poly = c_Q
			else:
				tc_poly = c_Q

	if mr_in_poly is not None and tr_poly is None and p_poly is None:
		# Tích phân MR(Q) = sum m_k * Q^k ==> TR(Q) = sum (m_k / (k+1)) * Q^(k+1)
		tr_poly = [Fraction(0)] + [mr_in_poly[k] / Fraction(k + 1) for k in range(len(mr_in_poly))]

	if p_poly is not None and tr_poly is None:
		# TR(Q) = P(Q) * Q
		tr_poly = [Fraction(0)] + list(p_poly)
	elif tr_poly is not None and p_poly is None and len(tr_poly) >= 2 and tr_poly[0] == 0:
		p_poly = tr_poly[1:]

	if tc_poly is None:
		if vc_in_poly is not None:
			tc_poly = list(vc_in_poly)
			tc_poly[0] = tc_poly[0] + fc_in_val
		elif avc_in_poly is not None:
			tc_poly = [fc_in_val] + list(avc_in_poly)
		elif mc_in_poly is not None:
			tc_poly = [fc_in_val] + [mc_in_poly[k] / Fraction(k + 1) for k in range(len(mc_in_poly))]
		elif ac_in_str is not None:
			tc_poly = _extract_poly_times_var(ac_in_str, var_name="Q", ans_val=ans_val)
			if tc_poly is not None and fc_in_val != 0 and tc_poly[0] == 0:
				tc_poly[0] = fc_in_val

	if tr_poly is None or tc_poly is None:
		raise ValueError("Hãy nhập hàm giá P(Q) (hoặc Qd, TR, MR) và hàm chi phí (TC, hoặc VC+FC, AVC+FC, MC+FC, AC) theo Q.")

	# Lợi nhuận Pi(Q) = TR(Q) - TC(Q)
	max_len = max(len(tr_poly), len(tc_poly))
	pi_poly = [
		(tr_poly[k] if k < len(tr_poly) else Fraction(0)) - (tc_poly[k] if k < len(tc_poly) else Fraction(0))
		for k in range(max_len)
	]
	mr_poly = _poly_deriv_list(tr_poly)
	mc_poly = _poly_deriv_list(tc_poly)
	dpi_poly = _poly_deriv_list(pi_poly)
	d2pi_poly = _poly_deriv_list(dpi_poly)

	fc_val = tc_poly[0] if tc_poly else Fraction(0)
	vc_poly = [Fraction(0)] + tc_poly[1:] if len(tc_poly) > 1 else [Fraction(0)]
	avc_poly = tc_poly[1:] if len(tc_poly) > 1 else [Fraction(0)]

	# Tìm sản lượng tối đa hóa lợi nhuận Q* > 0 (MR = MC và Pi''(Q*) < 0, chọn điểm cho lợi nhuận lớn nhất)
	crit_q = [r for r, _ in _solve_poly_all_real_roots(dpi_poly) if r > 0]
	max_cands = [q_c for q_c in crit_q if _poly_eval_float([float(c) for c in d2pi_poly], q_c) < -1e-9]
	tr_f_c = [float(c) for c in tr_poly]
	tc_f_c = [float(c) for c in tc_poly]
	if max_cands:
		best_q = max(max_cands, key=lambda qc: _poly_eval_float(tr_f_c, qc) - _poly_eval_float(tc_f_c, qc))
	elif crit_q:
		best_q = max(crit_q, key=lambda qc: _poly_eval_float(tr_f_c, qc) - _poly_eval_float(tc_f_c, qc))
	else:
		best_q = None

	# Sản lượng tối đa hóa doanh thu (MR = 0 và MR'(Q) < 0)
	mr_deriv = _poly_deriv_list(mr_poly)
	mr_roots = [r for r, _ in _solve_poly_all_real_roots(mr_poly) if r > 0]
	mr_max_cands = [r for r in mr_roots if _poly_eval_float([float(c) for c in mr_deriv], r) < -1e-9]
	rev_max_note = ""
	if mr_max_cands or mr_roots:
		pool_mr = mr_max_cands if mr_max_cands else mr_roots
		q_rmax = max(pool_mr, key=lambda qr: _poly_eval_float(tr_f_c, qr))
		tr_max = _poly_eval_float(tr_f_c, q_rmax)
		rev_max_note = f" Tối đa hóa doanh thu (MR = 0) tại Q_TR = {_format_number(q_rmax, prefer_fraction)}, TR_max = {_format_number(tr_max, prefer_fraction)}."

	# Ngưỡng hòa vốn dài hạn AC_min (khi MC = AC <=> Q * MC(Q) - TC(Q) = 0)
	q_mc_poly = [Fraction(0)] + list(mc_poly)
	ac_min_eq = [
		(q_mc_poly[k] if k < len(q_mc_poly) else Fraction(0)) - (tc_poly[k] if k < len(tc_poly) else Fraction(0))
		for k in range(max(len(q_mc_poly), len(tc_poly)))
	]
	ac_roots = [r for r, _ in _solve_poly_all_real_roots(ac_min_eq) if r > 0]
	ac_min_note = ""
	if ac_roots:
		q_ac = min(ac_roots, key=lambda qa: _poly_eval_float(tc_f_c, qa) / qa)
		p_ac = _poly_eval_float(tc_f_c, q_ac) / q_ac
		ac_min_note = f" Điểm cực tiểu chi phí bình quân (ngưỡng hòa vốn): Q_AC = {_format_number(q_ac, prefer_fraction)}, AC_min = {_format_number(p_ac, prefer_fraction)}."

	# Điểm đóng cửa AVC_min (khi AVC'(Q) = 0 trên Q > 0 hoặc tại cận Q -> 0+ nếu AVC đồng biến)
	d_avc_poly = _poly_deriv_list(avc_poly)
	avc_f_c = [float(c) for c in avc_poly]
	avc_roots = [r for r, _ in _solve_poly_all_real_roots(d_avc_poly) if r > 0]
	avc_min_note = ""
	if avc_roots:
		q_avc = min(avc_roots, key=lambda qv: _poly_eval_float(avc_f_c, qv))
		p_avc = _poly_eval_float(avc_f_c, q_avc)
		avc_min_note = f" Điểm đóng cửa (AVC_min): Q_AVC = {_format_number(q_avc, prefer_fraction)}, AVC_min = {_format_number(p_avc, prefer_fraction)}."
	elif len(avc_poly) >= 1 and _poly_eval_float([float(c) for c in d_avc_poly], 1.0) >= 0:
		p_avc0 = float(avc_poly[0])
		avc_min_note = f" Điểm đóng cửa (AVC_min tại Q → 0+): AVC_min = {_format_number(p_avc0, prefer_fraction)}."

	pi_shutdown = -float(fc_val)
	should_shutdown = False
	ref_mrmc_note = ""

	if best_q is None:
		should_shutdown = True
	else:
		q_fr = _to_exact_fraction(best_q)
		q_eval = float(q_fr) if q_fr is not None else best_q
		tr_val = _poly_eval_float([float(c) for c in tr_poly], q_eval)
		tc_val = _poly_eval_float([float(c) for c in tc_poly], q_eval)
		pi_val = tr_val - tc_val
		p_val = tr_val / q_eval if q_eval > 0 else 0.0
		mc_val = _poly_eval_float([float(c) for c in mc_poly], q_eval)
		lerner = (p_val - mc_val) / p_val if p_val > 0 else 0.0
		if pi_val < pi_shutdown - 1e-9:
			should_shutdown = True
			q_ref_s = _format_number(q_fr if q_fr is not None else best_q, prefer_fraction)
			ref_mrmc_note = (
				f" (Nếu cố sản xuất tại MR = MC với Q = {q_ref_s}, P = {_format_number(p_val, prefer_fraction)} "
				f"thì doanh nghiệp lỗ nặng hơn: Π = {_format_number(pi_val, prefer_fraction)} < -FC = {_format_number(pi_shutdown, prefer_fraction)})"
			)

	if should_shutdown:
		pi_shut_s = _format_number(-fc_val, prefer_fraction)
		spoken = (
			f"QUYẾT ĐỊNH ĐÓNG CỬA (ngắn hạn): Doanh nghiệp nên ngừng sản xuất Q* = 0 để tối thiểu hóa lỗ bằng chi phí cố định, "
			f"Lợi nhuận Π_max = -FC = {pi_shut_s}{ref_mrmc_note}."
			+ rev_max_note
			+ ac_min_note
			+ avc_min_note
		)
		visual = (
			f"Phân tích Tối ưu hóa Doanh nghiệp (Kinh tế Vi mô):\n"
			f"  • Hàm tổng doanh thu : TR(Q) = {_format_poly_coeffs(tr_poly, 'Q')}\n"
			f"  • Hàm doanh thu biên : MR(Q) = {_format_poly_coeffs(mr_poly, 'Q')}\n"
			f"  • Hàm tổng chi phí   : TC(Q) = {_format_poly_coeffs(tc_poly, 'Q')}  (Chi phí cố định FC = {_format_number(fc_val, prefer_fraction)})\n"
			f"  • Hàm chi phí biên   : MC(Q) = {_format_poly_coeffs(mc_poly, 'Q')}\n"
			f"  • Hàm chi phí biến đổi bình quân: AVC(Q) = {_format_poly_coeffs(avc_poly, 'Q')}\n"
			f"  • Kết luận tối ưu hóa ngắn hạn: NÊN ĐÓNG CỬA (Q* = 0)\n"
			f"    - Giá bán không đủ bù chi phí biến đổi bình quân (P < AVC){ref_mrmc_note}\n"
			f"    - Lợi nhuận tối ưu (lỗ tối thiểu): Π(0) = -FC = {pi_shut_s}"
			+ (f"\n  • Tối đa hóa doanh thu (MR = 0):{rev_max_note}" if rev_max_note else "")
			+ (f"\n  • Cực tiểu chi phí bình quân:{ac_min_note}" if ac_min_note else "")
			+ (f"\n  • Điểm đóng cửa (AVC_min):{avc_min_note}" if avc_min_note else "")
		)
		return spoken, visual, f"Q*=0 (Đóng cửa), Pi_max={pi_shut_s}"

	q_s = _format_number(q_fr if q_fr is not None else best_q, prefer_fraction)
	p_s = _format_number(p_val, prefer_fraction)
	pi_s = _format_number(pi_val, prefer_fraction)
	mc_s = _format_number(mc_val, prefer_fraction)
	lerner_s = _format_number(lerner, prefer_fraction)

	spoken = (
		f"Tối đa hóa lợi nhuận (MR = MC): Sản lượng tối ưu Q* = {q_s}, Giá bán P* = {p_s}, "
		f"Tổng doanh thu TR = {_format_number(tr_val, prefer_fraction)}, Tổng chi phí TC = {_format_number(tc_val, prefer_fraction)}, "
		f"Lợi nhuận cực đại Pi_max = {pi_s} (MC = {mc_s}, Chỉ số độc quyền Lerner L = {lerner_s})."
		+ rev_max_note
		+ ac_min_note
		+ avc_min_note
	)
	visual = (
		f"Phân tích Tối ưu hóa Doanh nghiệp (Kinh tế Vi mô):\n"
		f"  • Hàm tổng doanh thu : TR(Q) = {_format_poly_coeffs(tr_poly, 'Q')}\n"
		f"  • Hàm doanh thu biên : MR(Q) = {_format_poly_coeffs(mr_poly, 'Q')}\n"
		f"  • Hàm tổng chi phí   : TC(Q) = {_format_poly_coeffs(tc_poly, 'Q')}  (Chi phí cố định FC = {_format_number(fc_val, prefer_fraction)})\n"
		f"  • Hàm chi phí biên   : MC(Q) = {_format_poly_coeffs(mc_poly, 'Q')}\n"
		f"  • Hàm chi phí biến đổi bình quân: AVC(Q) = {_format_poly_coeffs(avc_poly, 'Q')}\n"
		f"  • Tối đa hóa lợi nhuận (MR = MC):\n"
		f"    - Sản lượng tối ưu : Q* = {q_s}\n"
		f"    - Giá bán tối ưu   : P* = {p_s}\n"
		f"    - Lợi nhuận cực đại: Π_max = TR - TC = {pi_s} (TR = {_format_number(tr_val, prefer_fraction)}, TC = {_format_number(tc_val, prefer_fraction)})\n"
		f"    - Chi phí biên tại Q*: MC(Q*) = {mc_s} | Hệ số thế lực thị trường Lerner L = (P* - MC)/P* = {lerner_s}"
		+ (f"\n  • Tối đa hóa doanh thu (MR = 0):{rev_max_note}" if rev_max_note else "")
		+ (f"\n  • Cực tiểu chi phí bình quân:{ac_min_note}" if ac_min_note else "")
		+ (f"\n  • Điểm đóng cửa (AVC_min):{avc_min_note}" if avc_min_note else "")
	)
	return spoken, visual, f"Q*={q_s}, P*={p_s}, Pi_max={pi_s}"


def _solve_symbolic_equation_system(
	raw_eqs: str,
	ans_val: float = 0.0,
	prefer_fraction: bool = True,
	is_macro: bool = False,
) -> tuple[str, str, str]:
	eq_list = [e.strip() for e in re.split(r"[;\r\n]+", raw_eqs.strip()) if e.strip()]
	if not eq_list:
		raise ValueError("Chưa nhập các phương trình của hệ.")

	parsed_eqs: list[str] = []
	var_set: set[str] = set()

	for eq in eq_list:
		if "=" not in eq:
			raise ValueError(f"Phương trình '{eq}' thiếu dấu '='.")
		lhs, rhs = eq.split("=", 1)
		diff_expr = f"({lhs.strip()}) - ({rhs.strip()})"
		prep_diff = _preprocess_math_expr(diff_expr)
		parsed_eqs.append(prep_diff)
		for m_tok in re.finditer(r"\b([a-zA-Z_][a-zA-Z0-9_]*)\b(?!\s*\()", prep_diff):
			tok = m_tok.group(1)
			if tok not in _ALWAYS_CONST_NAMES:
				var_set.add(tok)

	if not var_set:
		raise ValueError("Không tìm thấy biến số nào trong hệ phương trình.")

	priority_order = ["x", "y", "z", "t", "Y", "r", "P", "Q", "Qd", "Qs", "Yd", "C", "I", "G", "T", "Tr", "NX", "X", "IM", "S", "M", "L", "Q1", "Q2", "K", "E"]
	var_names = sorted(
		var_set,
		key=lambda v: (priority_order.index(v) if v in priority_order else 999, v),
	)
	n_vars = len(var_names)
	n_eqs = len(parsed_eqs)

	zero_env = {v: 0.0 for v in var_names}
	zero_env.update({"Ans": ans_val, "ans": ans_val})
	test_env = {v: float(i + 1) * 1.37 for i, v in enumerate(var_names)}
	test_env.update({"Ans": ans_val, "ans": ans_val})

	is_linear = True
	aug_fraction_rows: list[list[Fraction]] = []

	try:
		for expr in parsed_eqs:
			f0 = _safe_eval_expr(expr, zero_env)
			row_fracs: list[Fraction] = []
			for v in var_names:
				env_p1 = dict(zero_env)
				env_p1[v] = 1.0
				c0 = _safe_eval_expr(expr, env_p1) - f0

				env_t1 = dict(test_env)
				env_t1[v] += 1.0
				ct = _safe_eval_expr(expr, env_t1) - _safe_eval_expr(expr, test_env)
				if abs(c0 - ct) > 1e-6:
					is_linear = False
					break
				row_fracs.append(Fraction(c0).limit_denominator(100000))
			if not is_linear:
				break
			row_fracs.append(Fraction(-f0).limit_denominator(100000))
			aug_fraction_rows.append(row_fracs)
	except Exception:
		is_linear = False

	if is_linear and aug_fraction_rows:
		sp_lin, vis_lin, clip_lin = _solve_linear_system(aug_fraction_rows, var_names=var_names, prefer_fraction=prefer_fraction)
		rref_aug, rk_aug, _ = _matrix_rref_and_rank(aug_fraction_rows)
		if rk_aug == n_vars and (is_macro or any(v in var_set for v in ("Y", "C", "I", "G", "T", "NX", "Yd"))):
			val_map = {var_names[i]: float(rref_aug[i][n_vars]) for i in range(n_vars)}
			macro_notes_sp: list[str] = []
			macro_notes_vis: list[str] = []
			if "T" in val_map and "G" in val_map:
				tr_v = val_map.get("Tr", 0.0)
				budget = val_map["T"] - val_map["G"] - tr_v
				b_status = "Thặng dư ngân sách" if budget > 1e-9 else ("Thâm hụt ngân sách" if budget < -1e-9 else "Ngân sách cân bằng")
				b_str = _format_number(budget, prefer_fraction)
				macro_notes_sp.append(f"Cán cân ngân sách B = {b_str} ({b_status})")
				macro_notes_vis.append(f"  • Cán cân ngân sách (B = T - G - Tr): {b_str} ({b_status})")
			if "X" in val_map and "IM" in val_map and "NX" not in val_map:
				nx_v = val_map["X"] - val_map["IM"]
				nx_status = "Xuất siêu (Thặng dư thương mại)" if nx_v > 1e-9 else ("Nhập siêu (Thâm hụt thương mại)" if nx_v < -1e-9 else "Cán cân thương mại cân bằng")
				nx_str = _format_number(nx_v, prefer_fraction)
				macro_notes_sp.append(f"Xuất khẩu ròng NX = {nx_str} ({nx_status})")
				macro_notes_vis.append(f"  • Xuất khẩu ròng (NX = X - IM): {nx_str} ({nx_status})")
			if macro_notes_sp:
				sp_lin = sp_lin + " " + "; ".join(macro_notes_sp) + "."
				vis_lin = vis_lin + "\n\nChỉ tiêu Kinh tế vĩ mô bổ sung:\n" + "\n".join(macro_notes_vis)
		return sp_lin, vis_lin, clip_lin

	if n_eqs != n_vars:
		raise ValueError(f"Hệ phương trình phi tuyến có {n_eqs} phương trình nhưng có {n_vars} ẩn ({', '.join(var_names)}).")

	base_seeds = [
		[1.2 + 1.5 * i for i in range(n_vars)],
		[3.5 - 1.3 * i for i in range(n_vars)],
		[-1.7 + 2.3 * i for i in range(n_vars)],
		[-2.5 - 1.4 * i for i in range(n_vars)],
		[0.5 + 0.8 * i for i in range(n_vars)],
		[10.0 + 7.0 * i for i in range(n_vars)],
		[100.0 + 50.0 * i for i in range(n_vars)],
	]
	if n_vars == 2:
		for sx in (-10.0, -3.5, -1.2, 0.4, 1.3, 3.7, 12.0):
			for sy in (-10.0, -3.5, -1.2, 0.4, 1.3, 3.7, 12.0):
				if abs(sx - sy) > 0.2:
					base_seeds.append([sx, sy])

	found_sols: list[list[float]] = []
	eps = 1e-6

	for seed in base_seeds:
		cur_vals = list(seed)
		converged = False
		for _ in range(80):
			try:
				env_cur = {var_names[i]: cur_vals[i] for i in range(n_vars)}
				env_cur.update({"Ans": ans_val, "ans": ans_val})
				f_vals = [_safe_eval_expr(expr, env_cur) for expr in parsed_eqs]
				if not all(math.isfinite(v) for v in f_vals):
					break
				res_norm = math.sqrt(sum(v * v for v in f_vals))
				if res_norm <= 1e-8:
					converged = True
					break
				aug_j: list[list[float]] = []
				for r_i, expr in enumerate(parsed_eqs):
					row_j: list[float] = []
					for c_i in range(n_vars):
						env_step = dict(env_cur)
						h_c = max(eps, abs(cur_vals[c_i]) * 1e-6)
						env_step[var_names[c_i]] += h_c
						df = (_safe_eval_expr(expr, env_step) - f_vals[r_i]) / h_c
						row_j.append(df)
					row_j.append(-f_vals[r_i])
					aug_j.append(row_j)
				delta = _solve_float_linear_system(aug_j)
				if delta is None:
					break
				step_norm = math.sqrt(sum(d * d for d in delta))
				scale = 1.0 if step_norm <= 50.0 else (50.0 / step_norm)
				cur_vals = [cur_vals[i] + scale * delta[i] for i in range(n_vars)]
			except Exception:
				break
		if not converged:
			try:
				env_cur = {var_names[i]: cur_vals[i] for i in range(n_vars)}
				env_cur.update({"Ans": ans_val, "ans": ans_val})
				f_vals = [_safe_eval_expr(expr, env_cur) for expr in parsed_eqs]
				if all(math.isfinite(v) for v in f_vals) and math.sqrt(sum(v * v for v in f_vals)) <= 1e-5:
					converged = True
			except Exception:
				pass
		if converged:
			cleaned_sol: list[float] = []
			for v_c in cur_vals:
				if abs(v_c) < 1e-9:
					v_c = 0.0
				elif abs(v_c - round(v_c)) <= 1e-5:
					v_c = float(round(v_c))
				cleaned_sol.append(v_c)
			if not any(math.sqrt(sum((a - b) ** 2 for a, b in zip(ex, cleaned_sol))) <= 1e-3 for ex in found_sols):
				found_sols.append(cleaned_sol)

	if not found_sols:
		msg = "Hệ phương trình phi tuyến không có nghiệm thực (hoặc vô nghiệm)."
		return msg, msg, ""

	found_sols.sort(key=lambda s: tuple(round(x, 4) for x in s))
	if len(found_sols) == 1:
		sol = found_sols[0]
		sol_parts = [f"{var_names[i]} = {_format_number(sol[i], prefer_fraction)}" for i in range(n_vars)]
		spoken = "Nghiệm của hệ phương trình: " + ", ".join(sol_parts) + "."
		visual = "Nghiệm của hệ phương trình:\n  " + "\n  ".join(sol_parts)
		return spoken, visual, ", ".join(sol_parts)

	spoken_list: list[str] = []
	visual_list: list[str] = [f"Tìm thấy {len(found_sols)} bộ nghiệm thực của hệ phương trình:"]
	for idx_s, sol in enumerate(found_sols, start=1):
		s_str = ", ".join(f"{var_names[i]} = {_format_number(sol[i], prefer_fraction)}" for i in range(n_vars))
		spoken_list.append(f"Bộ nghiệm {idx_s}: ({s_str})")
		visual_list.append(f"  • Bộ nghiệm {idx_s}: {s_str}")
	spoken = f"Hệ có {len(found_sols)} bộ nghiệm: " + "; ".join(spoken_list) + "."
	visual = "\n".join(visual_list)
	return spoken, visual, "; ".join(spoken_list)


def _macro_multipliers(inner: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	args = _split_top_level_args(inner)
	mpc = 0.0
	t_rate = 0.0
	mpm = 0.0
	mpi = 0.0

	pos_vals: list[float] = []
	for a in args:
		if "=" in a:
			k, v = a.split("=", 1)
			k_clean = k.strip().lower()
			val = _safe_eval_expr(v, {"Ans": ans_val})
			if k_clean in ("mpc", "cm", "c"):
				mpc = val
			elif k_clean in ("t", "tax"):
				t_rate = val
			elif k_clean in ("mpm", "imm", "im", "m"):
				mpm = val
			elif k_clean in ("mpi", "im_inv", "i"):
				mpi = val
		else:
			pos_vals.append(_safe_eval_expr(a, {"Ans": ans_val}))

	if pos_vals:
		mpc = pos_vals[0]
	if len(pos_vals) >= 2:
		t_rate = pos_vals[1]
	if len(pos_vals) >= 3:
		mpm = pos_vals[2]
	if len(pos_vals) >= 4:
		mpi = pos_vals[3]

	denom = 1.0 - mpc * (1.0 - t_rate) - mpi + mpm
	if abs(denom) <= 1e-12:
		raise ValueError("Mẫu số của số nhân bằng 0 (1 - MPC*(1 - t) - MPI + MPM = 0).")

	k_g = 1.0 / denom
	k_t = -mpc / denom
	k_tr = mpc / denom
	k_b = (1.0 - mpc) / denom

	kg_s = _format_number(k_g, prefer_fraction)
	kt_s = _format_number(k_t, prefer_fraction)
	ktr_s = _format_number(k_tr, prefer_fraction)
	kb_s = _format_number(k_b, prefer_fraction)

	instab_warn_sp = ""
	instab_warn_vis = ""
	if denom < 0:
		instab_warn_sp = " Cảnh báo: Độ dốc tổng cầu a1 > 1 nên mô hình Keynes mất ổn định (không hội tụ)."
		instab_warn_vis = "\n  • Cảnh báo: Độ dốc đường tổng cầu a1 > 1 ==> Mô hình Keynes KHÔNG HỘI TỤ (mất ổn định kinh tế)."

	spoken = (
		f"Với MPC = {mpc:g}, t = {t_rate:g}, MPM = {mpm:g}, MPI = {mpi:g}: "
		f"Số nhân chi tiêu k = {kg_s}; Số nhân thuế k_T = {kt_s}; "
		f"Số nhân trợ cấp k_Tr = {ktr_s}; Số nhân ngân sách cân bằng k_B = {kb_s}.{instab_warn_sp}"
	)
	visual = (
		f"Phân tích Số nhân Kinh tế vĩ mô (MPC = {mpc:g}, t = {t_rate:g}, MPM = {mpm:g}, MPI = {mpi:g}):\n"
		f"  • Độ dốc đường tổng cầu (AD): a1 = MPC*(1 - t) + MPI - MPM = {1.0 - denom:.6g}\n"
		f"  • Số nhân chi tiêu (Số nhân tổng cầu): k = 1 / (1 - a1) = {kg_s}\n"
		f"  • Số nhân thuế tự định: k_T = -MPC * k = {kt_s}\n"
		f"  • Số nhân chi chuyển nhượng (trợ cấp): k_Tr = +MPC * k = {ktr_s}\n"
		f"  • Số nhân ngân sách cân bằng (k + k_T = (1 - MPC)*k): k_B = {kb_s}{instab_warn_vis}"
	)
	return spoken, visual, _format_number(k_g, prefer_fraction=False)


def _money_multiplier(inner: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	raw_args = _split_top_level_args(inner)
	c_val: float | None = None
	r_val: float | None = None
	er_val: float = 0.0
	b_val: float | None = None
	pos_vals: list[float] = []
	for a in raw_args:
		if "=" in a:
			k, v = a.split("=", 1)
			k_low = k.strip().lower()
			val = _safe_eval_expr(v, {"Ans": ans_val})
			if k_low in ("c", "cr", "cu"):
				c_val = val
			elif k_low in ("r", "rr", "rb", "rd"):
				r_val = val
			elif k_low in ("er", "re"):
				er_val = val
			elif k_low in ("b", "mb", "h", "m0"):
				b_val = val
		else:
			pos_vals.append(_safe_eval_expr(a, {"Ans": ans_val}))
	if c_val is None and len(pos_vals) >= 1:
		c_val = pos_vals[0]
	if r_val is None and len(pos_vals) >= 2:
		r_val = pos_vals[1]
	if b_val is None and len(pos_vals) >= 3:
		b_val = pos_vals[2]
	if c_val is None or r_val is None:
		raise ValueError("Cú pháp số nhân tiền tệ: mmult(tỷ_lệ_tiền_mặt_c, tỷ_lệ_dự_trữ_r, [cơ_sở_tiền_B]).")
	c_ratio = c_val
	r_ratio = r_val + er_val
	args = [c_ratio, r_ratio] + ([b_val] if b_val is not None else [])
	if c_ratio + r_ratio <= 0:
		raise ValueError("Tổng tỷ lệ (c + r) phải dương.")
	mm = (c_ratio + 1.0) / (c_ratio + r_ratio)
	mm_s = _format_number(mm, prefer_fraction)
	if len(args) >= 3:
		base_b = args[2]
		ms = mm * base_b
		ms_s = _format_number(ms, prefer_fraction)
		spoken = f"Số nhân tiền tệ mM = (c + 1)/(c + r) = {mm_s}. Với cơ sở tiền B = {base_b:g}, Mức cung tiền MS = mM * B = {ms_s}."
		visual = (
			f"Mô hình Cung tiền & Số nhân tiền tệ (c = {c_ratio:g}, r = {r_ratio:g}):\n"
			f"  • Số nhân tiền tệ: mM = (c + 1) / (c + r) = {mm_s}\n"
			f"  • Cơ sở tiền (tiền mạnh): B = {base_b:g}\n"
			f"  • Mức cung tiền: MS = mM * B = {ms_s}"
		)
		return spoken, visual, _format_number(ms, prefer_fraction=False)

	spoken = f"Số nhân tiền tệ mM = (c + 1)/(c + r) = {mm_s}."
	visual = f"Số nhân tiền tệ (với c = {c_ratio:g}, r = {r_ratio:g}):\n  • mM = (c + 1) / (c + r) = {mm_s}"
	return spoken, visual, _format_number(mm, prefer_fraction=False)


# ---------------------------------------------------------------------------
# 8. Bộ Giải Xác Suất Thống Kê, Bayes, BNN Rời Rạc, Hồi Quy, Ước Lượng & Kiểm Định (Kèm P-value)
# ---------------------------------------------------------------------------
def _evaluate_bayes_theorem(inner: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	if "|" not in inner and ";" not in inner:
		raise ValueError("Cú pháp công thức Bayes: bayes(P_A1 P_A2 ... | P_B_A1 P_B_A2 ...), ngăn cách bằng dấu '|' hoặc ';'.")
	sep = "|" if "|" in inner else ";"
	left_s, right_s = inner.split(sep, 1)
	raw_pa = [t.strip() for t in re.split(r"[,\s]+", left_s.strip()) if t.strip()]
	raw_pba = [t.strip() for t in re.split(r"[,\s]+", right_s.strip()) if t.strip()]
	if len(raw_pa) != len(raw_pba) or not raw_pa:
		raise ValueError(f"Số xác suất tiên nghiệm P(A_i) ({len(raw_pa)}) phải bằng số xác suất có điều kiện P(B|A_i) ({len(raw_pba)}).")

	pa_list = [_parse_number_or_fraction(t, ans_val=ans_val) for t in raw_pa]
	pba_list = [_parse_number_or_fraction(t, ans_val=ans_val) for t in raw_pba]

	if sum(pa_list) == Fraction(100):
		pa_list = [p / Fraction(100) for p in pa_list]
	if any(p > Fraction(1) for p in pba_list):
		pba_list = [p / Fraction(100) for p in pba_list]

	if abs(float(sum(pa_list)) - 1.0) > 1e-4:
		raise ValueError(f"Tổng các xác suất của hệ đầy đủ P(A_i) phải bằng 1 (hiện tại tổng = {_format_number(sum(pa_list), prefer_fraction)}).")

	joint_list = [pa * pba for pa, pba in zip(pa_list, pba_list)]
	p_b = sum(joint_list, Fraction(0))
	if p_b <= 0:
		raise ValueError("Xác suất đầy đủ P(B) = 0, không thể tính xác suất hậu nghiệm Bayes.")

	post_list = [j / p_b for j in joint_list]
	pb_str = _format_number(p_b, prefer_fraction=prefer_fraction)
	post_sp: list[str] = []
	post_vis: list[str] = [
		f"Công thức Xác suất Đầy đủ & Định lý Bayes ({len(pa_list)} giả thuyết):",
		f"  • Xác suất đầy đủ: P(B) = ∑ P(A_i)*P(B|A_i) = {pb_str}",
		"  • Xác suất hậu nghiệm Bayes P(A_i | B) = P(A_i)*P(B|A_i) / P(B):",
	]
	for idx, (pa, pba, jv, post) in enumerate(zip(pa_list, pba_list, joint_list, post_list), start=1):
		p_s = _format_number(post, prefer_fraction=prefer_fraction)
		j_s = _format_number(jv, prefer_fraction=prefer_fraction)
		post_sp.append(f"P(A{idx}|B) = {p_s}")
		post_vis.append(
			f"    - Nhóm A{idx}: P(A{idx})*P(B|A{idx}) = {j_s}  ==>  P(A{idx} | B) = {p_s}"
		)

	spoken = f"Xác suất đầy đủ P(B) = {pb_str}. Xác suất Bayes: " + "; ".join(post_sp) + "."
	visual = "\n".join(post_vis)
	return spoken, visual, _format_fraction_cell(p_b, prefer_fraction=prefer_fraction)


def _evaluate_discrete_rv(inner: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	if "|" not in inner and ";" not in inner:
		raise ValueError("Cú pháp bảng phân phối xác suất: rv(dãy_giá_trị_x | dãy_xác_suất_p).")
	sep = "|" if "|" in inner else ";"
	left_s, right_s = inner.split(sep, 1)
	raw_x = [t.strip() for t in re.split(r"[,\s]+", left_s.strip()) if t.strip()]
	raw_p = [t.strip() for t in re.split(r"[,\s]+", right_s.strip()) if t.strip()]
	if len(raw_x) != len(raw_p) or not raw_x:
		raise ValueError(f"Số giá trị x_i ({len(raw_x)}) không khớp với số xác suất p_i ({len(raw_p)}).")

	x_list = [_parse_number_or_fraction(t, ans_val=ans_val) for t in raw_x]
	p_list = [_parse_number_or_fraction(t, ans_val=ans_val) for t in raw_p]
	if sum(p_list) == Fraction(100) and all(p >= 0 for p in p_list):
		p_list = [p / Fraction(100) for p in p_list]
	if any(p < 0 or p > 1 for p in p_list):
		raise ValueError("Mỗi xác suất p_i phải nằm trong đoạn [0, 1] (không được âm hoặc lớn hơn 1).")
	if abs(float(sum(p_list)) - 1.0) > 1e-4:
		raise ValueError(f"Tổng các xác suất p_i phải bằng 1 (hiện tại tổng = {_format_number(sum(p_list), prefer_fraction)}).")

	ex = sum((x * p for x, p in zip(x_list, p_list)), Fraction(0))
	ex2 = sum((x * x * p for x, p in zip(x_list, p_list)), Fraction(0))
	vx = ex2 - ex * ex
	std_x = math.sqrt(max(0.0, float(vx)))
	max_p = max(p_list)
	modes = [_format_fraction_cell(x, prefer_fraction) for x, p in zip(x_list, p_list) if p == max_p]

	ex_s = _format_number(ex, prefer_fraction)
	ex2_s = _format_number(ex2, prefer_fraction)
	vx_s = _format_number(vx, prefer_fraction)
	std_s = _format_number(std_x, prefer_fraction)

	spoken = (
		f"Biến ngẫu nhiên rời rạc X: Kỳ vọng E(X) = {ex_s}, E(X^2) = {ex2_s}, "
		f"Phương sai V(X) = {vx_s}, Độ lệch chuẩn sigma = {std_s}, Tin chắc nhất (Mode) Mod(X) = {', '.join(modes)}."
	)
	visual = (
		f"Phân tích Biến Ngẫu Nhiên Rời Rạc X:\n"
		f"  • Kỳ vọng toán: E(X) = ∑ x_i*p_i = {ex_s}\n"
		f"  • Mô-men cấp 2: E(X^2) = ∑ x_i^2*p_i = {ex2_s}\n"
		f"  • Phương sai  : V(X) = E(X^2) - [E(X)]^2 = {vx_s}\n"
		f"  • Độ lệch chuẩn: σ(X) = √V(X) = {std_s}\n"
		f"  • Giá trị tin chắc nhất (Mode): Mod(X) = {', '.join(modes)} (với p_max = {_format_number(max_p, prefer_fraction)})"
	)
	return spoken, visual, _format_fraction_cell(ex, prefer_fraction=prefer_fraction)


def _evaluate_descriptive_stats(inner: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	if "|" in inner or ";" in inner:
		sep = "|" if "|" in inner else ";"
		left_s, right_s = inner.split(sep, 1)
		raw_x = [tok.strip() for tok in re.split(r"[,\s]+", left_s.strip()) if tok.strip()]
		raw_n = [tok.strip() for tok in re.split(r"[,\s]+", right_s.strip()) if tok.strip()]
		if len(raw_x) != len(raw_n) or not raw_x:
			raise ValueError(f"Số giá trị x_i ({len(raw_x)}) không khớp với số tần số n_i ({len(raw_n)}).")
		x_vals: list[float] = []
		for tok in raw_x:
			m_int = re.match(r"^([-+]?\d+(?:\.\d+)?)\s*-\s*([-+]?\d+(?:\.\d+)?)$", tok)
			if m_int:
				a_v = float(m_int.group(1))
				b_v = float(m_int.group(2))
				x_vals.append(0.5 * (a_v + b_v))
			else:
				x_vals.append(_safe_eval_expr(tok, {"Ans": ans_val}))
		n_vals = [_safe_eval_expr(tok, {"Ans": ans_val}) for tok in raw_n]
	else:
		tokens = [tok.strip() for tok in re.split(r"[,\s]+", inner.strip()) if tok.strip()]
		x_vals = [_safe_eval_expr(tok, {"Ans": ans_val}) for tok in tokens]
		n_vals = [1.0 for _ in x_vals]

	total_n = sum(n_vals)
	if total_n <= 1:
		raise ValueError("Kích thước mẫu n phải lớn hơn 1 để tính phương sai mẫu.")

	sum_nx = sum(x * ni for x, ni in zip(x_vals, n_vals))
	sum_nx2 = sum((x * x) * ni for x, ni in zip(x_vals, n_vals))
	mean_v = sum_nx / total_n
	ss_dev = sum(ni * ((x - mean_v) ** 2) for x, ni in zip(x_vals, n_vals))
	var_unadj = ss_dev / total_n
	std_unadj = math.sqrt(max(0.0, var_unadj))
	var_adj = ss_dev / (total_n - 1.0)
	std_adj = math.sqrt(max(0.0, var_adj))

	n_str = str(int(round(total_n))) if abs(total_n - round(total_n)) <= 1e-9 else f"{total_n:g}"
	mean_s = _format_number(mean_v, prefer_fraction)
	var_adj_s = _format_number(var_adj, prefer_fraction)
	std_adj_s = _format_number(std_adj, prefer_fraction)
	var_u_s = _format_number(var_unadj, prefer_fraction)
	std_u_s = _format_number(std_unadj, prefer_fraction)

	spoken = (
		f"Thống kê mẫu n = {n_str}: Trung bình mẫu x_ngang = {mean_s}. "
		f"Phương sai mẫu hiệu chỉnh s^2 = {var_adj_s}, Độ lệch chuẩn hiệu chỉnh s = {std_adj_s}. "
		f"Phương sai chưa hiệu chỉnh S_x^2 = {var_u_s}, Độ lệch chuẩn chưa hiệu chỉnh S_x = {std_u_s}. "
		f"Tổng Sigma(n_i*x_i) = {_format_number(sum_nx, prefer_fraction)}, Tổng Sigma(n_i*x_i^2) = {_format_number(sum_nx2, prefer_fraction)}."
	)
	visual = (
		f"Kết quả Thống kê Mô tả Mẫu (Cỡ mẫu n = {n_str}):\n"
		f"  • Tổng ∑(n_i * x_i)     = {_format_number(sum_nx, prefer_fraction)}\n"
		f"  • Tổng ∑(n_i * x_i^2)   = {_format_number(sum_nx2, prefer_fraction)}\n"
		f"  • Trung bình mẫu (x̄)    = {mean_s}\n"
		f"  • Phương sai hiệu chỉnh (chia n-1): s^2 = {var_adj_s}  ==>  Độ lệch chuẩn s = {std_adj_s}\n"
		f"  • Phương sai mẫu (chia n)         : S^2 = {var_u_s}  ==>  Độ lệch chuẩn S = {std_u_s}\n"
		f"  • Giá trị nhỏ nhất Min = {min(x_vals):g} | Giá trị lớn nhất Max = {max(x_vals):g}"
	)
	return spoken, visual, _format_number(mean_v, prefer_fraction=False)


def _evaluate_linear_regression(inner: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	if "|" not in inner and ";" not in inner:
		raise ValueError("Cú pháp hồi quy: reg(dãy_x | dãy_y), ngăn cách dãy X và dãy Y bằng dấu '|' hoặc ';'.")
	sep = "|" if "|" in inner else ";"
	left_s, right_s = inner.split(sep, 1)
	x_vals = [_safe_eval_expr(t, {"Ans": ans_val}) for t in re.split(r"[,\s]+", left_s.strip()) if t.strip()]
	y_vals = [_safe_eval_expr(t, {"Ans": ans_val}) for t in re.split(r"[,\s]+", right_s.strip()) if t.strip()]
	if len(x_vals) != len(y_vals) or len(x_vals) < 2:
		raise ValueError(f"Hai dãy X ({len(x_vals)} phần tử) và Y ({len(y_vals)} phần tử) phải có cùng độ dài >= 2.")

	n = len(x_vals)
	mx = sum(x_vals) / n
	my = sum(y_vals) / n
	ssx = sum((x - mx) ** 2 for x in x_vals)
	ssy = sum((y - my) ** 2 for y in y_vals)
	sxy = sum((x - mx) * (y - my) for x, y in zip(x_vals, y_vals))
	if ssx <= 1e-15 or ssy <= 1e-15:
		raise ValueError("Phương sai của X hoặc Y bằng 0, không thể lập hàm hồi quy.")

	b1 = sxy / ssx
	b0 = my - b1 * mx
	r_xy = sxy / math.sqrt(ssx * ssy)
	r2 = r_xy * r_xy
	cov_unadj = sxy / n
	cov_adj = sxy / (n - 1)

	b0_s = _format_number(b0, prefer_fraction)
	r_s = _format_number(r_xy, prefer_fraction=False)
	r2_s = _format_number(r2, prefer_fraction=False)
	sign_b1 = "+" if b1 >= 0 else "-"
	abs_b1_s = _format_number(abs(b1), prefer_fraction)
	eq_str = f"y_hat = {b0_s} {sign_b1} {abs_b1_s}*x"

	t_stat_str = ""
	if n > 2 and abs(r_xy) < 1.0:
		t_qs = r_xy * math.sqrt((n - 2) / (1.0 - r2))
		p_val = 2.0 * (1.0 - _student_t_cdf(abs(t_qs), n - 2))
		t_stat_str = f", Thống kê kiểm định tương quan T_qs = {_format_number(t_qs, prefer_fraction=False)} (df = {n - 2}, p-value = {p_val:.4g})"

	spoken = (
		f"Hồi quy tuyến tính n = {n}: Phương trình {eq_str}. "
		f"Hệ số tương quan mẫu r = {r_s}, Hệ số xác định R^2 = {r2_s} ({r2*100:.2f}%). "
		f"Trung bình x_ngang = {_format_number(mx, prefer_fraction)}, y_ngang = {_format_number(my, prefer_fraction)}{t_stat_str}."
	)
	visual = (
		f"Phân tích Tương quan & Hồi quy Tuyến tính (n = {n}):\n"
		f"  • Trung bình mẫu: x̄ = {_format_number(mx, prefer_fraction)} | ȳ = {_format_number(my, prefer_fraction)}\n"
		f"  • Hiệp phương sai: Cov(X,Y) = {_format_number(cov_unadj, prefer_fraction)} (hiệu chỉnh: {_format_number(cov_adj, prefer_fraction)})\n"
		f"  • Hệ số tương quan Pearson: r = {r_s}\n"
		f"  • Hệ số xác định mô hình : R^2 = {r2_s} ({r2*100:.2f}%)\n"
		f"  • Phương trình hồi quy tuyến tính Y theo X: {eq_str}"
		+ (f"\n  • Kiểm định H0 (ρ = 0): {t_stat_str.lstrip(', ')}" if t_stat_str else "")
	)
	return spoken, visual, eq_str


def _confidence_interval_mean(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	args = [_safe_eval_expr(a, {"Ans": ans_val}) for a in _split_top_level_args(inner)]
	if len(args) < 3:
		raise ValueError("Cú pháp ước lượng trung bình: ci_mean(x_ngang, độ_lệch_chuẩn_s, cỡ_mẫu_n, [độ_tin_cậy = 0.95]).")
	x_bar, s_val, n_val = args[0], args[1], args[2]
	if n_val < 2 or s_val <= 0:
		raise ValueError("Cỡ mẫu n phải >= 2 và độ lệch chuẩn s phải > 0.")
	alpha = _normalize_alpha(args[3] if len(args) >= 4 else 0.95)
	conf = 1.0 - alpha
	df = int(round(n_val)) - 1
	se = s_val / math.sqrt(n_val)

	z_crit = _norm_inv(1.0 - alpha / 2.0)
	t_crit = abs(_student_t_inv_cdf(1.0 - alpha / 2.0, df))
	eps_z = z_crit * se
	eps_t = t_crit * se

	spoken = (
		f"Ước lượng trung bình với độ tin cậy {conf*100:g}% (alpha = {alpha:g}, sai số chuẩn SE = {se:.6g}): "
		f"1. Theo phân phối Student t(df={df}): t_(alpha/2) = {t_crit:.5g}, độ chính xác epsilon = {eps_t:.6g}, "
		f"khoảng tin cậy đối xứng ({x_bar - eps_t:.6g}; {x_bar + eps_t:.6g}). "
		f"2. Theo phân phối Chuẩn Z: z_(alpha/2) = {z_crit:.5g}, độ chính xác epsilon = {eps_z:.6g}, "
		f"khoảng tin cậy đối xứng ({x_bar - eps_z:.6g}; {x_bar + eps_z:.6g})."
	)
	visual = (
		f"Ước lượng Khoảng tin cậy cho Trung bình μ (x̄ = {x_bar:g}, s = {s_val:g}, n = {n_val:g}, 1-α = {conf*100:g}%):\n"
		f"  • Sai số chuẩn: SE = s / √n = {se:.6g}\n"
		f"  [TH1: Chưa biết σ, dùng phân phối Student T({df})]:\n"
		f"    - Phân vị hai phía: t_({alpha/2:g})({df}) = {t_crit:.6g}  ==>  Độ chính xác ε = {eps_t:.6g}\n"
		f"    - Khoảng tin cậy đối xứng: ({x_bar - eps_t:.6g} ; {x_bar + eps_t:.6g})\n"
		f"    - Ước lượng 1 phía (t_(α) = {abs(_student_t_inv_cdf(1.0 - alpha, df)):.6g}): Tối thiểu μ > {x_bar - abs(_student_t_inv_cdf(1.0 - alpha, df))*se:.6g} | Tối đa μ < {x_bar + abs(_student_t_inv_cdf(1.0 - alpha, df))*se:.6g}\n"
		f"  [TH2: Đã biết σ hoặc mẫu lớn n ≥ 30 dùng phân phối Chuẩn Z]:\n"
		f"    - Phân vị hai phía: z_({alpha/2:g}) = {z_crit:.6g} (Φ_0 = {(1.0 - alpha)/2.0:g})  ==>  Độ chính xác ε = {eps_z:.6g}\n"
		f"    - Khoảng tin cậy đối xứng: ({x_bar - eps_z:.6g} ; {x_bar + eps_z:.6g})"
	)
	return spoken, visual, f"({x_bar - eps_t:.6g}; {x_bar + eps_t:.6g})"


def _confidence_interval_prop(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	args = [_safe_eval_expr(a, {"Ans": ans_val}) for a in _split_top_level_args(inner)]
	if len(args) < 2:
		raise ValueError("Cú pháp ước lượng tỷ lệ: ci_prop(số_phần_tử_m_hoặc_tần_suất_f, cỡ_mẫu_n, [độ_tin_cậy = 0.95]).")
	first_arg, n_val = args[0], args[1]
	f_val = (first_arg / n_val) if first_arg >= 1.0 else first_arg
	if not (0.0 < f_val < 1.0):
		raise ValueError("Tần suất mẫu f phải nằm trong khoảng (0, 1).")
	alpha = _normalize_alpha(args[2] if len(args) >= 3 else 0.95)
	conf = 1.0 - alpha
	z_two = _norm_inv(1.0 - alpha / 2.0)
	z_one = _norm_inv(1.0 - alpha)
	se = math.sqrt(f_val * (1.0 - f_val) / n_val)
	eps = z_two * se
	spoken = (
		f"Ước lượng tỷ lệ p với tần suất mẫu f = {_format_number(f_val)}, n = {n_val:g}, độ tin cậy {conf*100:g}%: "
		f"z_(alpha/2) = {z_two:.5g}, Độ chính xác epsilon = {eps:.6g}, "
		f"Khoảng tin cậy đối xứng ({f_val - eps:.6g}; {f_val + eps:.6g})."
	)
	visual = (
		f"Ước lượng Khoảng tin cậy cho Tỷ lệ p (f = {_format_number(f_val)}, n = {n_val:g}, 1-α = {conf*100:g}%):\n"
		f"  • Sai số chuẩn: SE = √[f(1-f)/n] = {se:.6g}\n"
		f"  • Phân vị chuẩn: z_({alpha/2:g}) = {z_two:.6g}  ==>  Độ chính xác ε = {eps:.6g}\n"
		f"  • Khoảng tin cậy đối xứng: ({f_val - eps:.6g} ; {f_val + eps:.6g})\n"
		f"  • Ước lượng 1 phía (z_({alpha:g}) = {z_one:.6g}): Tối thiểu p > {f_val - z_one*se:.6g} | Tối đa p < {f_val + z_one*se:.6g}"
	)
	return spoken, visual, f"({f_val - eps:.6g}; {f_val + eps:.6g})"


def _confidence_interval_var(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	args = [_safe_eval_expr(a, {"Ans": ans_val}) for a in _split_top_level_args(inner)]
	if len(args) < 2:
		raise ValueError("Cú pháp ước lượng phương sai: ci_var(độ_lệch_chuẩn_mẫu_s, cỡ_mẫu_n, [độ_tin_cậy = 0.95]).")
	s_val, n_val = args[0], args[1]
	if n_val < 2 or s_val <= 0:
		raise ValueError("Cỡ mẫu n phải >= 2 và độ lệch chuẩn mẫu s phải > 0.")
	alpha = _normalize_alpha(args[2] if len(args) >= 3 else 0.95)
	conf = 1.0 - alpha
	df = int(round(n_val)) - 1
	chi2_high = _chi2_inv_cdf(1.0 - alpha / 2.0, df)
	chi2_low = _chi2_inv_cdf(alpha / 2.0, df)
	num = df * (s_val ** 2)
	var_min = num / chi2_high
	var_max = num / chi2_low
	spoken = (
		f"Ước lượng phương sai sigma^2 (với s = {s_val:g}, s^2 = {s_val**2:.6g}, n = {n_val:g}, df = {df}, độ tin cậy {conf*100:g}%): "
		f"Chi2_(alpha/2) = {chi2_high:.6g}, Chi2_(1-alpha/2) = {chi2_low:.6g}. "
		f"Khoảng tin cậy phương sai sigma^2 thuộc ({var_min:.6g}; {var_max:.6g}); "
		f"Độ lệch chuẩn sigma thuộc ({math.sqrt(var_min):.6g}; {math.sqrt(var_max):.6g})."
	)
	visual = (
		f"Ước lượng Khoảng tin cậy cho Phương sai σ^2 (s = {s_val:g}, n = {n_val:g}, df = {df}, 1-α = {conf*100:g}%):\n"
		f"  • Phân vị Chi-bình phương: χ^2_({alpha/2:g})({df}) = {chi2_high:.6g} | χ^2_({1.0-alpha/2:g})({df}) = {chi2_low:.6g}\n"
		f"  • Khoảng tin cậy cho phương sai σ^2   : ({var_min:.6g} ; {var_max:.6g})\n"
		f"  • Khoảng tin cậy cho độ lệch chuẩn σ : ({math.sqrt(var_min):.6g} ; {math.sqrt(var_max):.6g})"
	)
	return spoken, visual, f"({var_min:.6g}; {var_max:.6g})"


def _sample_size_mean(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	args = [_safe_eval_expr(a, {"Ans": ans_val}) for a in _split_top_level_args(inner)]
	if len(args) < 2:
		raise ValueError("Cú pháp tìm cỡ mẫu trung bình: comau_tb(s_hoặc_sigma, độ_chính_xác_tối_đa_eps0, [độ_tin_cậy = 0.95]).")
	s_val, eps0 = args[0], args[1]
	alpha = _normalize_alpha(args[2] if len(args) >= 3 else 0.95)
	conf = 1.0 - alpha
	z_crit = _norm_inv(1.0 - alpha / 2.0)
	n_exact = ((z_crit * s_val) / eps0) ** 2
	n_min = int(math.ceil(n_exact - 1e-12))
	spoken = (
		f"Với s = {s_val:g}, độ chính xác tối đa epsilon_0 = {eps0:g}, độ tin cậy {conf*100:g}% (z_(alpha/2) = {z_crit:.5g}): "
		f"n >= ({z_crit:.5g} * {s_val:g} / {eps0:g})^2 = {n_exact:.6g} ==> Cỡ mẫu tối thiểu n = {n_min}."
	)
	return spoken, spoken, str(n_min)


def _sample_size_prop(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	args = [_safe_eval_expr(a, {"Ans": ans_val}) for a in _split_top_level_args(inner)]
	if not args:
		raise ValueError("Cú pháp tìm cỡ mẫu tỷ lệ: comau_tyle(độ_chính_xác_eps0, [tần_suất_f = 0.5], [độ_tin_cậy = 0.95]).")
	eps0 = args[0]
	f_val = args[1] if len(args) >= 2 else 0.5
	if len(args) >= 2 and eps0 > 0.12 >= f_val > 0.0:
		eps0, f_val = f_val, eps0
	alpha = _normalize_alpha(args[2] if len(args) >= 3 else 0.95)
	conf = 1.0 - alpha
	z_crit = _norm_inv(1.0 - alpha / 2.0)
	n_exact = (z_crit ** 2) * f_val * (1.0 - f_val) / (eps0 ** 2)
	n_min = int(math.ceil(n_exact - 1e-12))
	spoken = (
		f"Với độ chính xác tối đa epsilon_0 = {eps0:g}, f = {f_val:g}, độ tin cậy {conf*100:g}% (z_(alpha/2) = {z_crit:.5g}): "
		f"n >= {n_exact:.6g} ==> Cỡ mẫu tối thiểu n = {n_min}."
	)
	return spoken, spoken, str(n_min)


def _normalize_alpha(raw_alpha: float) -> float:
	"""Chuẩn hóa mức ý nghĩa alpha: hỗ trợ 0.05 (alpha), 1 hoặc 5 (1%/5% = 0.01/0.05), 0.95 hoặc 95 (độ tin cậy 1-alpha)."""
	if raw_alpha >= 1.0:
		alpha = (1.0 - raw_alpha / 100.0) if raw_alpha >= 50.0 else (raw_alpha / 100.0)
	elif raw_alpha >= 0.5:
		alpha = 1.0 - raw_alpha
	else:
		alpha = raw_alpha
	if not (0.0 < alpha < 1.0):
		raise ValueError("Mức ý nghĩa alpha phải nằm trong (0, 1) (ví dụ 0.05 hoặc 5) hoặc độ tin cậy (ví dụ 0.95 hoặc 95).")
	return alpha


def _hypothesis_test_mean(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	args = [_safe_eval_expr(a, {"Ans": ans_val}) for a in _split_top_level_args(inner)]
	if len(args) < 4:
		raise ValueError("Cú pháp kiểm định trung bình: test_mean(x_ngang, mu0, s, n, [mức_ý_nghĩa_alpha = 0.05]).")
	x_bar, mu0, s_val, n_val = args[0], args[1], args[2], args[3]
	if n_val < 2 or s_val <= 0:
		raise ValueError("Cỡ mẫu n phải >= 2 và độ lệch chuẩn s phải > 0.")
	alpha = _normalize_alpha(args[4] if len(args) >= 5 else 0.05)
	df = int(round(n_val)) - 1
	t_qs = (x_bar - mu0) / (s_val / math.sqrt(n_val))
	t_two = abs(_student_t_inv_cdf(1.0 - alpha / 2.0, df))
	t_one = abs(_student_t_inv_cdf(1.0 - alpha, df))
	z_two = _norm_inv(1.0 - alpha / 2.0)
	z_one = _norm_inv(1.0 - alpha)

	pval_t_two = 2.0 * (1.0 - _student_t_cdf(abs(t_qs), df))
	pval_z_two = 2.0 * (1.0 - _norm_cdf(abs(t_qs)))

	dec_two_t = "BÁC BỎ H0 (chấp nhận H1: μ ≠ μ0)" if abs(t_qs) > t_two else "CHƯA ĐỦ CƠ SỞ BÁC BỎ H0 (chấp nhận H0)"
	dec_two_z = "BÁC BỎ H0" if abs(t_qs) > z_two else "CHẤP NHẬN H0"

	spoken = (
		f"Kiểm định trung bình H0: mu = {mu0:g} ở mức ý nghĩa alpha = {alpha:g}: "
		f"Giá trị thống kê quan sát T_qs = {t_qs:.6g}. "
		f"Theo Student t(df={df}): t_(alpha/2) = {t_two:.5g}, t_alpha = {t_one:.5g}, p-value (2 phía) = {pval_t_two:.4g} ==> Kiểm định 2 phía: {dec_two_t}. "
		f"Theo Chuẩn Z: z_(alpha/2) = {z_two:.5g}, z_alpha = {z_one:.5g}, p-value = {pval_z_two:.4g} ({dec_two_z})."
	)
	visual = (
		f"Kiểm định Giả thuyết Trung bình H0: μ = {mu0:g} (x̄ = {x_bar:g}, s = {s_val:g}, n = {n_val:g}, α = {alpha:g}):\n"
		f"  • Thống kê quan sát: T_qs (hoặc Z_qs) = (x̄ - μ0) / (s/√n) = {t_qs:.6g}\n"
		f"  • Theo phân phối Student T({df}) (p-value 2 phía = {pval_t_two:.5g}, 1 phía = {0.5*pval_t_two:.5g}):\n"
		f"    - Hai phía (H1: μ ≠ {mu0:g}): t_({alpha/2:g})({df}) = {t_two:.6g}  ==>  {dec_two_t}\n"
		f"    - Phía phải (H1: μ > {mu0:g}): t_({alpha:g})({df}) = {t_one:.6g}   ==>  {'BÁC BỎ H0' if t_qs > t_one else 'CHẤP NHẬN H0'}\n"
		f"    - Phía trái (H1: μ < {mu0:g}): -t_({alpha:g})({df}) = {-t_one:.6g} ==>  {'BÁC BỎ H0' if t_qs < -t_one else 'CHẤP NHẬN H0'}\n"
		f"  • Theo phân phối Chuẩn Z (p-value 2 phía = {pval_z_two:.5g}):\n"
		f"    - z_({alpha/2:g}) = {z_two:.6g} | z_({alpha:g}) = {z_one:.6g}  ==>  Kiểm định 2 phía: {dec_two_z}"
	)
	return spoken, visual, f"{t_qs:.6g}"


def _hypothesis_test_prop(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	args = [_safe_eval_expr(a, {"Ans": ans_val}) for a in _split_top_level_args(inner)]
	if len(args) < 3:
		raise ValueError("Cú pháp kiểm định tỷ lệ: test_prop(m_hoặc_f, p0, n, [mức_ý_nghĩa_alpha = 0.05]).")
	first_arg, p0, n_val = args[0], args[1], args[2]
	if p0 > 1.0 and 0.0 < n_val < 1.0:
		p0, n_val = n_val, p0
	f_val = (first_arg / n_val) if first_arg >= 1.0 else first_arg
	alpha = _normalize_alpha(args[3] if len(args) >= 4 else 0.05)

	z_qs = (f_val - p0) / math.sqrt(p0 * (1.0 - p0) / n_val)
	z_two = _norm_inv(1.0 - alpha / 2.0)
	z_one = _norm_inv(1.0 - alpha)
	pval_two = 2.0 * (1.0 - _norm_cdf(abs(z_qs)))
	dec_two = "BÁC BỎ H0 (chấp nhận H1: p ≠ p0)" if abs(z_qs) > z_two else "CHƯA ĐỦ CƠ SỞ BÁC BỎ H0 (chấp nhận H0)"

	spoken = (
		f"Kiểm định tỷ lệ H0: p = {p0:g} (với tần suất mẫu f = {_format_number(f_val)}, n = {n_val:g}, alpha = {alpha:g}): "
		f"Thống kê quan sát Z_qs = {z_qs:.6g}, p-value (2 phía) = {pval_two:.4g}. Giá trị tới hạn 2 phía z_(alpha/2) = {z_two:.5g}, 1 phía z_alpha = {z_one:.5g}. "
		f"Kết luận 2 phía: {dec_two}."
	)
	visual = (
		f"Kiểm định Giả thuyết Tỷ lệ H0: p = {p0:g} (f = {_format_number(f_val)}, n = {n_val:g}, α = {alpha:g}):\n"
		f"  • Thống kê quan sát: Z_qs = (f - p0) / √[p0(1-p0)/n] = {z_qs:.6g} (p-value 2 phía = {pval_two:.5g})\n"
		f"  • Hai phía (H1: p ≠ {p0:g}): z_({alpha/2:g}) = {z_two:.6g}  ==>  {dec_two}\n"
		f"  • Phía phải (H1: p > {p0:g}): z_({alpha:g}) = {z_one:.6g}   ==>  {'BÁC BỎ H0' if z_qs > z_one else 'CHẤP NHẬN H0'}\n"
		f"  • Phía trái (H1: p < {p0:g}): -z_({alpha:g}) = {-z_one:.6g} ==>  {'BÁC BỎ H0' if z_qs < -z_one else 'CHẤP NHẬN H0'}"
	)
	return spoken, visual, f"{z_qs:.6g}"


def _hypothesis_test_2mean(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	raw_args = _split_top_level_args(inner)
	if len(raw_args) < 6:
		raise ValueError("Cú pháp kiểm định 2 trung bình: test_2mean(x1, s1, n1, x2, s2, n2, [alpha = 0.05]) hoặc test_2mean(x1, x2, s1, s2, n1, n2, [alpha]).")
	# Hỗ trợ cả truyền theo từ khóa x1=..., s1=..., n1=... hoặc truyền theo vị trí
	kw_map: dict[str, float] = {}
	pos_vals: list[float] = []
	for ra in raw_args:
		if "=" in ra:
			k_s, v_s = ra.split("=", 1)
			kw_map[k_s.strip().lower()] = _safe_eval_expr(v_s, {"Ans": ans_val})
		else:
			pos_vals.append(_safe_eval_expr(ra, {"Ans": ans_val}))
	if {"x1", "x2", "s1", "s2", "n1", "n2"}.issubset(kw_map.keys()):
		x1, x2, s1, s2, n1, n2 = kw_map["x1"], kw_map["x2"], kw_map["s1"], kw_map["s2"], kw_map["n1"], kw_map["n2"]
		alpha = _normalize_alpha(kw_map.get("alpha", pos_vals[0] if pos_vals else 0.05))
	else:
		a0, a1, a2, a3, a4, a5 = pos_vals[0], pos_vals[1], pos_vals[2], pos_vals[3], pos_vals[4], pos_vals[5]
		alpha = _normalize_alpha(pos_vals[6] if len(pos_vals) >= 7 else 0.05)
		# Tự động nhận diện nếu người dùng nhập theo thứ tự (x1, x2, s1, s2, n1, n2):
		# Khi a4, a5 đều là số nguyên >= 2 (cỡ mẫu n1, n2) và:
		# - hoặc a2 không phải số nguyên / a2 < 2 (nên a2 không thể là n1)
		# - hoặc a4, a5 >= 10 tương đồng nhau trong khi a2, a3 đều nhỏ hơn hẳn a0, a1, a4, a5
		a2_is_int_n = (a2 >= 2.0 and abs(a2 - round(a2)) <= 1e-7)
		a4_is_int_n = (a4 >= 2.0 and abs(a4 - round(a4)) <= 1e-7)
		a5_is_int_n = (a5 >= 2.0 and abs(a5 - round(a5)) <= 1e-7)
		grouped_order = False
		if a4_is_int_n and a5_is_int_n:
			if not a2_is_int_n:
				grouped_order = True
			elif (
				a4 >= 10.0
				and a5 >= 10.0
				and 0.2 <= (a4 / a5) <= 5.0
				and 0.0 < a2 < 0.5 * min(abs(a0), a4)
				and 0.0 < a3 < 0.5 * min(abs(a1), a5)
				and abs(a0 - a1) <= 0.5 * max(abs(a0), abs(a1), 1.0)
			):
				grouped_order = True
		if grouped_order:
			x1, x2, s1, s2, n1, n2 = a0, a1, a2, a3, a4, a5
		else:
			x1, s1, n1, x2, s2, n2 = a0, a1, a2, a3, a4, a5

	se_z = math.sqrt((s1 * s1) / n1 + (s2 * s2) / n2)
	z_qs = (x1 - x2) / se_z
	df_pool = max(1, int(round(n1 + n2 - 2)))
	sp2 = ((n1 - 1.0) * (s1 * s1) + (n2 - 1.0) * (s2 * s2)) / df_pool
	t_pool = (x1 - x2) / math.sqrt(sp2 * (1.0 / n1 + 1.0 / n2))

	z_two = _norm_inv(1.0 - alpha / 2.0)
	t_two = abs(_student_t_inv_cdf(1.0 - alpha / 2.0, df_pool))
	pval_z = 2.0 * (1.0 - _norm_cdf(abs(z_qs)))
	pval_t = 2.0 * (1.0 - _student_t_cdf(abs(t_pool), df_pool))
	dec_z = "BÁC BỎ H0 (μ1 ≠ μ2)" if abs(z_qs) > z_two else "CHẤP NHẬN H0 (μ1 = μ2)"
	dec_t = "BÁC BỎ H0 (μ1 ≠ μ2)" if abs(t_pool) > t_two else "CHẤP NHẬN H0 (μ1 = μ2)"

	spoken = (
		f"Kiểm định 2 trung bình H0: mu1 = mu2 (Mẫu 1: x̄1={x1:g}, s1={s1:g}, n1={n1:g}; Mẫu 2: x̄2={x2:g}, s2={s2:g}, n2={n2:g}; alpha={alpha:g}): "
		f"1. Mẫu lớn / Z_qs = {z_qs:.6g} (z_(alpha/2) = {z_two:.5g}, p-value = {pval_z:.4g} ==> {dec_z}). "
		f"2. Phương sai gộp s_p^2 = {sp2:.6g}, T_qs = {t_pool:.6g} (t_(alpha/2)(df={df_pool}) = {t_two:.5g}, p-value = {pval_t:.4g} ==> {dec_t})."
	)
	return spoken, spoken, f"{z_qs:.6g}"


def _hypothesis_test_2prop(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	args = [_safe_eval_expr(a, {"Ans": ans_val}) for a in _split_top_level_args(inner)]
	if len(args) < 4:
		raise ValueError("Cú pháp kiểm định 2 tỷ lệ: test_2prop(m1_hoặc_f1, n1, m2_hoặc_f2, n2, [alpha = 0.05]).")
	a1, n1, a2, n2 = args[0], args[1], args[2], args[3]
	f1 = (a1 / n1) if a1 >= 1.0 else a1
	f2 = (a2 / n2) if a2 >= 1.0 else a2
	m1 = f1 * n1
	m2 = f2 * n2
	alpha = _normalize_alpha(args[4] if len(args) >= 5 else 0.05)

	p_pool = (m1 + m2) / (n1 + n2)
	se_pool = math.sqrt(max(0.0, p_pool * (1.0 - p_pool) * (1.0 / n1 + 1.0 / n2)))
	if se_pool <= 1e-15:
		z_qs = 0.0
	else:
		z_qs = (f1 - f2) / se_pool
	z_two = _norm_inv(1.0 - alpha / 2.0)
	pval_two = 2.0 * (1.0 - _norm_cdf(abs(z_qs)))
	dec = "BÁC BỎ H0 (p1 ≠ p2)" if abs(z_qs) > z_two else "CHẤP NHẬN H0 (p1 = p2)"

	spoken = (
		f"Kiểm định 2 tỷ lệ H0: p1 = p2 (f1 = {_format_number(f1)}, f2 = {_format_number(f2)}, tỷ lệ chung p_ngang = {_format_number(p_pool)}): "
		f"Z_qs = {z_qs:.6g}, z_(alpha/2) = {z_two:.5g}, p-value = {pval_two:.4g} ==> {dec}."
	)
	return spoken, spoken, f"{z_qs:.6g}"


def _hypothesis_test_var(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	"""Kiểm định 1 phương sai: test_var(s, sigma0, n, [alpha = 0.05])."""
	args = [_safe_eval_expr(a, {"Ans": ans_val}) for a in _split_top_level_args(inner)]
	if len(args) < 3:
		raise ValueError("Cú pháp kiểm định phương sai: test_var(s, sigma0, n, [alpha = 0.05]).")
	s_val, sig0, n_val = args[0], args[1], args[2]
	if n_val < 2 or s_val <= 0 or sig0 <= 0:
		raise ValueError("Cỡ mẫu n phải >= 2 và các độ lệch chuẩn s, sigma0 phải > 0.")
	alpha = _normalize_alpha(args[3] if len(args) >= 4 else 0.05)
	df = int(round(n_val)) - 1
	chi2_qs = df * (s_val ** 2) / (sig0 ** 2)
	c_low = _chi2_inv_cdf(alpha / 2.0, df)
	c_high = _chi2_inv_cdf(1.0 - alpha / 2.0, df)
	cdf_v = _chi2_cdf(chi2_qs, df)
	pval_v = min(1.0, 2.0 * min(cdf_v, 1.0 - cdf_v))
	dec = "BÁC BỎ H0 (σ^2 ≠ σ0^2)" if (chi2_qs < c_low or chi2_qs > c_high) else "CHẤP NHẬN H0 (σ^2 = σ0^2)"
	spoken = (
		f"Kiểm định phương sai H0: sigma = {sig0:g} (s = {s_val:g}, n = {n_val:g}, df = {df}, alpha = {alpha:g}): "
		f"Chi2_qs = (n-1)*s^2/sigma0^2 = {chi2_qs:.6g}, p-value (2 phía) = {pval_v:.4g}. Khoảng chấp nhận 2 phía ({c_low:.5g}; {c_high:.5g}) ==> {dec}."
	)
	return spoken, spoken, f"{chi2_qs:.6g}"


def _hypothesis_test_2var(inner: str, ans_val: float = 0.0) -> tuple[str, str, str]:
	"""Kiểm định 2 phương sai (Fisher F): test_2var(s1, n1, s2, n2, [alpha = 0.05])."""
	args = [_safe_eval_expr(a, {"Ans": ans_val}) for a in _split_top_level_args(inner)]
	if len(args) < 4:
		raise ValueError("Cú pháp kiểm định 2 phương sai: test_2var(s1, n1, s2, n2, [alpha = 0.05]).")
	s1, n1, s2, n2 = args[0], args[1], args[2], args[3]
	if n1 < 2 or n2 < 2 or s1 <= 0 or s2 <= 0:
		raise ValueError("Cỡ mẫu n1, n2 phải >= 2 và các độ lệch chuẩn s1, s2 phải > 0.")
	alpha = _normalize_alpha(args[4] if len(args) >= 5 else 0.05)
	df1 = int(round(n1)) - 1
	df2 = int(round(n2)) - 1
	f_qs = (s1 ** 2) / (s2 ** 2)
	f_high = _fisher_f_inv_cdf(1.0 - alpha / 2.0, df1, df2)
	f_low = _fisher_f_inv_cdf(alpha / 2.0, df1, df2)
	f_one = _fisher_f_inv_cdf(1.0 - alpha, df1, df2)
	cdf_f = _fisher_f_cdf(f_qs, df1, df2)
	pval_f = min(1.0, 2.0 * min(cdf_f, 1.0 - cdf_f))
	dec = "BÁC BỎ H0 (σ1^2 ≠ σ2^2)" if (f_qs < f_low or f_qs > f_high) else "CHẤP NHẬN H0 (σ1^2 = σ2^2)"
	spoken = (
		f"Kiểm định 2 phương sai Fisher F H0: sigma1^2 = sigma2^2 (df1 = {df1}, df2 = {df2}, alpha = {alpha:g}): "
		f"F_qs = s1^2/s2^2 = {f_qs:.6g}, p-value (2 phía) = {pval_f:.4g}. Giá trị tới hạn 2 phía F_(1-alpha/2) = {f_low:.5g}, F_(alpha/2) = {f_high:.5g}; "
		f"1 phía phải F_(alpha) = {f_one:.5g} ==> {dec}."
	)
	return spoken, spoken, f"{f_qs:.6g}"


# ---------------------------------------------------------------------------
# 8B. Bộ Giải Số Phức (a + bi, Cực r∠θ) & Giải Bất Phương Trình Chính Xác
# ---------------------------------------------------------------------------
def _format_complex(z: complex, prefer_fraction: bool = True) -> tuple[str, str]:
	re_v = 0.0 if abs(z.real) < 1e-11 else z.real
	im_v = 0.0 if abs(z.imag) < 1e-11 else z.imag
	if im_v == 0.0:
		s = _format_number(re_v, prefer_fraction=prefer_fraction)
		fr = _to_exact_fraction(re_v)
		clip = _format_fraction_cell(fr, prefer_fraction=prefer_fraction) if (prefer_fraction and fr is not None) else f"{re_v:.10g}"
		return s, clip

	def _fmt_part(v: float) -> str:
		if prefer_fraction:
			fr = _to_exact_fraction(v)
			if fr is not None and fr.denominator != 1 and abs(fr.denominator) <= 1000:
				return f"({fr.numerator}/{fr.denominator})"
		if abs(v - round(v)) <= 1e-9:
			return str(int(round(v)))
		return f"{v:.8g}"

	if re_v == 0.0:
		if abs(abs(im_v) - 1.0) <= 1e-9:
			s = "i" if im_v > 0 else "-i"
		else:
			s = f"{_fmt_part(im_v)}*i"
		return s, s

	re_s = _fmt_part(re_v)
	sign_s = "+" if im_v > 0 else "-"
	abs_im = abs(im_v)
	if abs(abs_im - 1.0) <= 1e-9:
		im_s = "i"
	else:
		im_s = f"{_fmt_part(abs_im)}*i"
	res = f"{re_s} {sign_s} {im_s}"
	return res, res


def _preprocess_complex_expr(expr: str) -> str:
	s = expr.strip()
	# Chuyển các cụm (r ∠ theta) hoặc r ∠ theta thành rect(r, theta) trước khi tiền xử lý
	s = re.sub(
		r"\(\s*([-+]?\d+(?:\.\d+)?(?:\s*/\s*\d+)?)\s*∠\s*([-+]?\d+(?:\.\d+)?(?:\s*/\s*\d+)?)\s*\)",
		r"rect(\1, \2)",
		s,
	)
	s = re.sub(
		r"([-+]?\d+(?:\.\d+)?(?:\s*/\s*\d+)?)\s*∠\s*([-+]?\d+(?:\.\d+)?(?:\s*/\s*\d+)?)",
		r"rect(\1, \2)",
		s,
	)
	s = _preprocess_math_expr(s)
	# Chuyển 3i hoặc 3*i thành 3*1j, i đứng độc lập thành 1j
	s = re.sub(r"(\d+(?:\.\d+)?)\s*\*?\b[ij]\b", r"(\1*1j)", s)
	s = re.sub(r"\b[ij]\b", "1j", s)
	return s


def _eval_complex_expr(expr: str, ans_val: complex | float = 0.0) -> complex:
	prep = _preprocess_complex_expr(expr)
	c_env: dict[str, object] = {
		"__builtins__": {},
		"pi": math.pi,
		"PI": math.pi,
		"e": math.e,
		"E": math.e,
		"Ans": ans_val,
		"ans": ans_val,
		"abs": abs,
		"sqrt": cmath.sqrt,
		"exp": cmath.exp,
		"ln": cmath.log,
		"log": lambda z, base=math.e: cmath.log(z) / cmath.log(base),
		"log10": cmath.log10,
		"sin": cmath.sin,
		"cos": cmath.cos,
		"tan": cmath.tan,
		"asin": cmath.asin,
		"acos": cmath.acos,
		"atan": cmath.atan,
		"sinh": cmath.sinh,
		"cosh": cmath.cosh,
		"tanh": cmath.tanh,
		"conj": lambda z: complex(z).conjugate(),
		"re": lambda z: complex(z).real,
		"im": lambda z: complex(z).imag,
		"arg": lambda z: cmath.phase(complex(z)),
		"argd": lambda z: math.degrees(cmath.phase(complex(z))),
		"rect": lambda r, deg: cmath.rect(float(r), math.radians(float(deg))),
		"rect_rad": lambda r, rad: cmath.rect(float(r), float(rad)),
		"polar": lambda z: complex(z),
	}
	res = eval(prep, c_env, {})
	return complex(res)


def _solve_complex_command(q_clean: str, fn_name: str = "", inner: str = "", ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	if fn_name in ("polar", "cuc"):
		z = _eval_complex_expr(inner, ans_val=ans_val)
		r = abs(z)
		rad = cmath.phase(z)
		deg = math.degrees(rad)
		z_s, _ = _format_complex(z, prefer_fraction=prefer_fraction)
		r_s = _format_number(r, prefer_fraction=prefer_fraction)
		deg_s = _format_number(deg, prefer_fraction=False)
		rad_s = _format_number(rad, prefer_fraction=prefer_fraction)
		spoken = f"Số phức z = {z_s} có dạng cực: Mô-đun r = {r_s}, Góc pha θ = {deg_s}° (tương đương {rad_s} rad)."
		visual = (
			f"Chuyển đổi Số phức sang Dạng cực (Lượng giác):\n"
			f"  • Dạng đại số : z = {z_s}\n"
			f"  • Mô-đun |z|  : r = {r_s}\n"
			f"  • Argument    : θ = {deg_s}° ({rad_s} rad)\n"
			f"  • Dạng cực    : {r_s} ∠ {deg_s}°"
		)
		return spoken, visual, f"{r_s} ∠ {deg_s}°"

	if fn_name in ("complex", "cplx", "sophuc"):
		return _solve_complex_command(inner, fn_name="", inner="", ans_val=ans_val, prefer_fraction=prefer_fraction)
	if fn_name in ("rect", "daiso"):
		args = _split_top_level_args(inner.replace("∠", ","))
		if len(args) < 2:
			raise ValueError("Cú pháp chuyển dạng cực sang đại số: rect(mô_đun_r, góc_độ_theta) hoặc rect(r ∠ theta).")
		r_v = _safe_eval_expr(args[0], {"Ans": ans_val})
		deg_v = _safe_eval_expr(args[1], {"Ans": ans_val})
		z = cmath.rect(r_v, math.radians(deg_v))
		z_s, clip_s = _format_complex(z, prefer_fraction=prefer_fraction)
		spoken = f"{_format_number(r_v)} ∠ {_format_number(deg_v, False)}° bằng {z_s}."
		return spoken, f"Dạng cực: {r_v:g} ∠ {deg_v:g}°\nDạng đại số: z = {z_s}", clip_s

	if q_clean.count("∠") == 1 and "(" not in q_clean and ")" not in q_clean:
		# Hỗ trợ cú pháp nhanh r ∠ θ đơn lẻ (ví dụ: 5 ∠ 53.13)
		parts = re.split(r"∠", q_clean, maxsplit=1)
		if len(parts) == 2:
			try:
				r_v = _safe_eval_expr(parts[0], {"Ans": ans_val})
				deg_v = _safe_eval_expr(parts[1], {"Ans": ans_val})
				z = cmath.rect(r_v, math.radians(deg_v))
				z_s, clip_s = _format_complex(z, prefer_fraction=prefer_fraction)
				spoken = f"Dạng đại số bằng {z_s}."
				return spoken, f"{r_v:g} ∠ {deg_v:g}° = {z_s}", clip_s
			except Exception:
				pass

	z = _eval_complex_expr(q_clean, ans_val=ans_val)
	z_s, clip_s = _format_complex(z, prefer_fraction=prefer_fraction)
	r = abs(z)
	deg = math.degrees(cmath.phase(z))
	if abs(z.imag) >= 1e-11:
		spoken = f"Bằng {z_s} (Mô-đun |z| = {_format_number(r, prefer_fraction)}, góc {_format_number(deg, False)}°)."
		visual = (
			f"Biểu thức số phức: {q_clean}\n"
			f"  • Dạng đại số : {z_s}\n"
			f"  • Dạng cực    : {_format_number(r, prefer_fraction)} ∠ {_format_number(deg, False)}°"
		)
	else:
		spoken = f"Bằng {z_s}"
		visual = f"Biểu thức: {q_clean}\nKết quả  : {z_s}"
	return spoken, visual, clip_s


def _ast_collect_denominators_and_abs(node: ast.AST, var_name: str) -> tuple[list[ast.AST], list[ast.AST]]:
	denoms: list[ast.AST] = []
	abs_args: list[ast.AST] = []
	for sub in ast.walk(node):
		if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Div):
			if _ast_depends_on(sub.right, var_name):
				denoms.append(sub.right)
		elif isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "abs" and sub.args:
			if _ast_depends_on(sub.args[0], var_name):
				abs_args.append(sub.args[0])
	return denoms, abs_args


def _solve_inequality_1d(raw_ineq: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	m_op = re.search(r"(<=|>=|<|>)", raw_ineq)
	if not m_op:
		raise ValueError("Bất phương trình phải chứa một trong các dấu: <, <=, >, >=.")
	op_str = m_op.group(1)
	lhs_s, rhs_s = raw_ineq.split(op_str, 1)
	expr_s = f"({lhs_s.strip()}) - ({rhs_s.strip()})"
	var_name = _detect_single_var_name(expr_s, default_var="x")

	def _eval_at(v: float) -> float | None:
		try:
			val = _safe_eval_expr(expr_s, {var_name: v, "x": v, "Ans": ans_val, "ans": ans_val})
			return val if math.isfinite(val) else None
		except Exception:
			return None

	def _holds(val: float | None) -> bool:
		if val is None:
			return False
		if abs(val) <= 1e-9:
			val = 0.0
		if op_str == "<":
			return val < -1e-9
		if op_str == "<=":
			return val <= 1e-9
		if op_str == ">":
			return val > 1e-9
		return val >= -1e-9

	# Thu thập tất cả điểm tới hạn: nghiệm của F(x) = 0, nghiệm mẫu số = 0, nghiệm bên trong abs(...) = 0
	crit_pts: list[float] = []

	def _add_crit(pt: float) -> None:
		if not math.isfinite(pt):
			return
		if abs(pt) < 1e-9:
			pt = 0.0
		elif abs(pt - round(pt)) <= 1e-7:
			pt = float(round(pt))
		if not any(abs(ex - pt) <= 1e-5 * max(1.0, abs(pt)) for ex in crit_pts):
			crit_pts.append(pt)

	# 1. Thử trích xuất đa thức chính xác trước
	poly_c = _extract_exact_poly_coeffs(expr_s, var_name=var_name, ans_val=ans_val)
	if poly_c is not None and _poly_deg(poly_c) >= 1:
		for r, _ in _solve_poly_all_real_roots(poly_c):
			_add_crit(r)
	else:
		# 2. Quét nghiệm tổng quát + phân tích mẫu số / abs() bằng AST
		try:
			prep = _preprocess_math_expr(expr_s)
			tree = ast.parse(prep, mode="eval")
			denoms, abs_args = _ast_collect_denominators_and_abs(tree, var_name)
			domain_args: list[ast.AST] = []
			for sub in ast.walk(tree):
				if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id in ("sqrt", "ln", "log", "log10", "log2") and sub.args:
					if _ast_depends_on(sub.args[0], var_name):
						domain_args.append(sub.args[0])
			for d_node in denoms + abs_args + domain_args:
				if hasattr(ast, "unparse"):
					sub_expr = ast.unparse(d_node)
					sub_poly = _extract_exact_poly_coeffs(sub_expr, var_name=var_name, ans_val=ans_val)
					if sub_poly is not None and _poly_deg(sub_poly) >= 1:
						for r, _ in _solve_poly_all_real_roots(sub_poly):
							_add_crit(r)
					else:
						sub_fn = lambda v, se=sub_expr: _safe_eval_expr(se, {var_name: v, "x": v, "Ans": ans_val})
						for r in _find_real_roots_smart(sub_fn):
							_add_crit(r)
		except Exception:
			pass

		# Tìm nghiệm của biểu thức chính F(x) = 0
		# Với phân thức F(x) = N(x)/D(x), ta quét đổi dấu và tìm nghiệm trên từng đoạn
		f_fn = lambda v: _safe_eval_expr(expr_s, {var_name: v, "x": v, "Ans": ans_val, "ans": ans_val})
		for r in _find_real_roots_smart(f_fn):
			_add_crit(r)

	crit_pts.sort()

	# Xây dựng các phần tử nghiệm: khoảng mở (lo, hi) và điểm đơn [c, c]
	segments: list[tuple[float, float, bool, bool]] = []
	bounds = [-float("inf")] + crit_pts + [float("inf")]

	for i in range(len(bounds) - 1):
		lo, hi = bounds[i], bounds[i + 1]
		if math.isinf(lo) and math.isinf(hi):
			test_x = 0.0
		elif math.isinf(lo):
			test_x = hi - 1.0
		elif math.isinf(hi):
			test_x = lo + 1.0
		else:
			test_x = 0.5 * (lo + hi)

		if _holds(_eval_at(test_x)):
			segments.append((lo, hi, False, False))

		if not math.isinf(hi):
			# Kiểm tra điểm tới hạn hi có thỏa mãn bất phương trình không (nếu làm mẫu = 0 thì _eval_at trả về None -> False)
			if _holds(_eval_at(hi)):
				segments.append((hi, hi, True, True))

	if not segments:
		msg = f"Bất phương trình {raw_ineq} VÔ NGHIỆM (S = ∅)."
		return msg, msg, "∅"

	# Gộp các khoảng/điểm kề nhau
	merged: list[tuple[float, float, bool, bool]] = [segments[0]]
	for seg in segments[1:]:
		prev = merged[-1]
		if abs(prev[1] - seg[0]) <= 1e-7 and (prev[3] or seg[2]):
			merged[-1] = (prev[0], seg[1], prev[2], seg[3])
		else:
			merged.append(seg)

	# Kiểm tra nếu gộp thành toàn bộ tập số thực R
	if len(merged) == 1 and math.isinf(merged[0][0]) and math.isinf(merged[0][1]):
		msg = f"Bất phương trình {raw_ineq} nghiệm đúng với MỌI {var_name} ∈ ℝ = (-∞; +∞)."
		return msg, msg, "(-∞; +∞)"

	parts_str: list[str] = []
	for lo, hi, inc_lo, inc_hi in merged:
		if not math.isinf(lo) and not math.isinf(hi) and abs(lo - hi) <= 1e-8 and inc_lo and inc_hi:
			parts_str.append("{" + _format_number(lo, prefer_fraction) + "}")
		else:
			lb = "[" if (inc_lo and not math.isinf(lo)) else "("
			rb = "]" if (inc_hi and not math.isinf(hi)) else ")"
			lo_s = "-∞" if math.isinf(lo) else _format_number(lo, prefer_fraction)
			hi_s = "+∞" if math.isinf(hi) else _format_number(hi, prefer_fraction)
			parts_str.append(f"{lb}{lo_s}; {hi_s}{rb}")

	sol_str = " ∪ ".join(parts_str)
	spoken = f"Tập nghiệm của bất phương trình là {var_name} thuộc {sol_str}."
	visual = f"Bất phương trình: {raw_ineq}\nTập nghiệm: S = {sol_str}"
	return spoken, visual, sol_str


def _generate_function_table(inner: str, ans_val: float = 0.0, prefer_fraction: bool = True) -> tuple[str, str, str]:
	args = _split_top_level_args(inner)
	if len(args) < 3:
		raise ValueError("Cú pháp bảng giá trị TABLE: table(f(x), bắt_đầu, kết_thúc, [bước_nhảy = 1]).")
	expr_s = args[0]
	var_name = _detect_single_var_name(expr_s, default_var="x")
	start_v = _safe_eval_expr(args[1], {"Ans": ans_val})
	end_v = _safe_eval_expr(args[2], {"Ans": ans_val})
	step_v = abs(_safe_eval_expr(args[3], {"Ans": ans_val})) if len(args) >= 4 else 1.0
	if step_v <= 1e-12:
		raise ValueError("Bước nhảy phải dương.")
	if end_v < start_v:
		start_v, end_v = end_v, start_v

	rows: list[str] = []
	spoken_rows: list[str] = []
	cur = start_v
	count = 0
	while cur <= end_v + 1e-9 and count < 40:
		try:
			yv = _safe_eval_expr(expr_s, {var_name: cur, "x": cur, "Ans": ans_val})
			y_s = _format_number(yv, prefer_fraction=prefer_fraction)
		except Exception:
			y_s = "Không xác định"
		x_s = _format_number(cur, prefer_fraction=prefer_fraction)
		rows.append(f"  {var_name} = {x_s:<12} | f({var_name}) = {y_s}")
		spoken_rows.append(f"{var_name} = {x_s} thì y = {y_s}")
		cur += step_v
		count += 1

	spoken = f"Bảng giá trị f({var_name}) = {expr_s}: " + "; ".join(spoken_rows[:10]) + ("..." if len(spoken_rows) > 10 else ".")
	visual = f"Bảng giá trị (TABLE) hàm số f({var_name}) = {expr_s} (từ {start_v:g} đến {end_v:g}, bước {step_v:g}):\n" + "\n".join(rows)
	return spoken, visual, "\n".join(rows)


# ---------------------------------------------------------------------------
# 9. Bộ Điều Phối Lệnh Tổng Hợp (Unified Command Dispatcher)
# ---------------------------------------------------------------------------
def _split_top_level_args(arg_str: str, sep: str = ",") -> list[str]:
	parts: list[str] = []
	cur: list[str] = []
	depth = 0
	for ch in arg_str:
		if ch in "([{":
			depth += 1
			cur.append(ch)
		elif ch in ")]}":
			depth = max(0, depth - 1)
			cur.append(ch)
		elif ch == sep and depth == 0:
			parts.append("".join(cur).strip())
			cur = []
		else:
			cur.append(ch)
	if cur:
		parts.append("".join(cur).strip())
	return parts


class CasioMathEngine:
	last_ans: float = 0.0
	last_spoken: str = "Chưa có phép tính nào."
	last_visual: str = "Chưa có phép tính nào."
	last_clipboard_value: str = ""
	prefer_fraction: bool = True
	history: list[tuple[str, str, str]] = []

	@classmethod
	def evaluate_query(cls, raw_query: str) -> tuple[str, str, str]:
		q = (raw_query or "").strip()
		if not q:
			return ("Hãy nhập biểu thức, ma trận, hệ phương trình hoặc hàm thống kê cần tính.", "Ô nhập trống.", "")

		try:
			spoken, visual, clip_val = cls._dispatch(q)
			cls.last_spoken = spoken
			cls.last_visual = visual
			cls.last_clipboard_value = clip_val
			cls.history.insert(0, (q, spoken, visual))
			if len(cls.history) > 60:
				cls.history.pop()
			return spoken, visual, clip_val
		except Exception as exc:
			err_msg = f"Lỗi cú pháp hoặc toán học: {exc}"
			return err_msg, err_msg, ""

	@classmethod
	def _dispatch(cls, q: str) -> tuple[str, str, str]:
		q_clean = q.strip()

		# Lệnh bộ nhớ M+, M-, MR, MC
		if q_clean.upper() in ("M+", "M-", "MR", "MC"):
			cmd = q_clean.upper()
			if cmd == "M+":
				_USER_VARIABLES["M"] = _USER_VARIABLES.get("M", 0.0) + cls.last_ans
				m_s = _format_number(_USER_VARIABLES["M"], cls.prefer_fraction)
				return f"Đã cộng Ans vào bộ nhớ M. Giá trị M hiện tại bằng {m_s}.", f"M = {m_s}", m_s
			if cmd == "M-":
				_USER_VARIABLES["M"] = _USER_VARIABLES.get("M", 0.0) - cls.last_ans
				m_s = _format_number(_USER_VARIABLES["M"], cls.prefer_fraction)
				return f"Đã trừ Ans khỏi bộ nhớ M. Giá trị M hiện tại bằng {m_s}.", f"M = {m_s}", m_s
			if cmd == "MC":
				_USER_VARIABLES["M"] = 0.0
				return "Đã xóa bộ nhớ M về 0.", "M = 0", "0"
			m_s = _format_number(_USER_VARIABLES.get("M", 0.0), cls.prefer_fraction)
			cls.last_ans = _USER_VARIABLES.get("M", 0.0)
			return f"Bộ nhớ M bằng {m_s}.", f"M = {m_s}", m_s

		m_func = re.match(r"^([a-zA-Z_][a-zA-Z0-9_]*)\s*\((.*)\)\s*$", q_clean, flags=re.DOTALL)

		if m_func:
			fn_name = m_func.group(1).strip().lower()
			inner = m_func.group(2).strip()

			# --- NHÓM 1: ĐẠI SỐ TUYẾN TÍNH (MA TRẬN, SYLVESTER & LEONTIEF) ---
			if fn_name in ("store", "luu", "sto"):
				args = _split_top_level_args(inner)
				if len(args) != 2:
					raise ValueError("Cú pháp lưu biến: store(TenBien, GiaTri) hoặc TenBien := GiaTri.")
				vn_c = args[0].strip()
				if not re.match(r"^[a-zA-Z_][a-zA-Z0-9_]*$", vn_c):
					raise ValueError(f"Tên biến không hợp lệ: {vn_c}")
				val_v = _safe_eval_expr(args[1], {"Ans": cls.last_ans, "ans": cls.last_ans})
				_USER_VARIABLES[vn_c] = val_v
				cls.last_ans = val_v
				v_fmt = _format_number(val_v, cls.prefer_fraction)
				return f"Đã lưu biến {vn_c} = {v_fmt}.", f"{vn_c} := {v_fmt}", v_fmt

			if fn_name in ("inv", "nghichdao", "inverse"):
				mat = _parse_matrix(inner, ans_val=cls.last_ans)
				det_v = _matrix_determinant(mat)
				inv_m = _matrix_inverse(mat)
				sp_mat, vis_mat = _format_matrix_spoken_and_visual(inv_m, title="Ma trận nghịch đảo A^(-1)", prefer_fraction=cls.prefer_fraction)
				det_str = _format_fraction_cell(det_v, prefer_fraction=cls.prefer_fraction)
				spoken = f"Định thức det(A) = {det_str}. {sp_mat}"
				visual = f"Định thức det(A) = {det_str} (≠ 0, ma trận khả nghịch)\n{vis_mat}"
				clip_rows = "; ".join(", ".join(_format_fraction_cell(c, prefer_fraction=cls.prefer_fraction) for c in r) for r in inv_m)
				return spoken, visual, clip_rows

			if fn_name in ("det", "dinhthuc", "determinant"):
				mat = _parse_matrix(inner, ans_val=cls.last_ans)
				det_v = _matrix_determinant(mat)
				cls.last_ans = float(det_v)
				f_str = _format_number(det_v, prefer_fraction=cls.prefer_fraction)
				inv_note = "Ma trận khả nghịch (det ≠ 0)." if det_v != 0 else "Ma trận suy biến / không khả nghịch (det = 0)."
				spoken = f"Định thức bằng {f_str}. {inv_note}"
				visual = f"det(A) = {f_str}\nNhận xét: {inv_note}"
				return spoken, visual, _format_fraction_cell(det_v, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("adj", "phuhop", "adjugate"):
				mat = _parse_matrix(inner, ans_val=cls.last_ans)
				adj_m = _matrix_adjugate(mat)
				sp_mat, vis_mat = _format_matrix_spoken_and_visual(adj_m, title="Ma trận phụ hợp adj(A)", prefer_fraction=cls.prefer_fraction)
				clip_rows = "; ".join(", ".join(_format_fraction_cell(c, prefer_fraction=cls.prefer_fraction) for c in r) for r in adj_m)
				return sp_mat, vis_mat, clip_rows

			if fn_name in ("rank", "hang"):
				mat = _parse_matrix(inner, ans_val=cls.last_ans)
				rref_m, rk, _ = _matrix_rref_and_rank(mat)
				cls.last_ans = float(rk)
				_, vis_rref = _format_matrix_spoken_and_visual(rref_m, title="Ma trận bậc thang rút gọn (RREF)", prefer_fraction=cls.prefer_fraction)
				spoken = f"Hạng của ma trận r(A) bằng {rk}."
				visual = f"Hạng của ma trận: r(A) = {rk}\n{vis_rref}"
				return spoken, visual, str(rk)

			if fn_name in ("rref", "bacthang", "gauss"):
				mat = _parse_matrix(inner, ans_val=cls.last_ans)
				rref_m, rk, _ = _matrix_rref_and_rank(mat)
				sp_m, vis_m = _format_matrix_spoken_and_visual(rref_m, title=f"Ma trận bậc thang rút gọn (Hạng = {rk})", prefer_fraction=cls.prefer_fraction)
				clip_rows = "; ".join(", ".join(_format_fraction_cell(c, prefer_fraction=cls.prefer_fraction) for c in r) for r in rref_m)
				return sp_m, vis_m, clip_rows

			if fn_name in ("trans", "transpose", "chuyenvi"):
				mat = _parse_matrix(inner, ans_val=cls.last_ans)
				m, n = len(mat), len(mat[0])
				tr_m = [[mat[r][c] for r in range(m)] for c in range(n)]
				sp_m, vis_m = _format_matrix_spoken_and_visual(tr_m, title="Ma trận chuyển vị A^T", prefer_fraction=cls.prefer_fraction)
				clip_rows = "; ".join(", ".join(_format_fraction_cell(c, prefer_fraction=cls.prefer_fraction) for c in r) for r in tr_m)
				return sp_m, vis_m, clip_rows

			if fn_name in ("trace", "vet"):
				mat = _parse_matrix(inner, ans_val=cls.last_ans)
				n = len(mat)
				if n == 0 or len(mat[0]) != n:
					raise ValueError("Vết ma trận trace(A) chỉ tính cho ma trận vuông.")
				tr_v = sum((mat[i][i] for i in range(n)), Fraction(0))
				cls.last_ans = float(tr_v)
				f_str = _format_number(tr_v, prefer_fraction=cls.prefer_fraction)
				return f"Vết ma trận trace(A) bằng {f_str}.", f"trace(A) = {f_str}", _format_fraction_cell(tr_v, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("eigen", "tririeng"):
				mat = _parse_matrix(inner, ans_val=cls.last_ans)
				return _matrix_eigenvalues(mat, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("qform", "sylvester", "dangtoanphuong"):
				mat = _parse_matrix(inner, ans_val=cls.last_ans)
				return _sylvester_quadratic_form(mat, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("leontief", "io"):
				return _solve_leontief_io(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("linsolve", "hephuongtrinh", "hpt", "eqsys"):
				if "=" in inner:
					return _solve_symbolic_equation_system(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction, is_macro=False)
				mat = _parse_matrix(inner, ans_val=cls.last_ans)
				return _solve_linear_system(mat, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("market", "cungcau", "thitruong"):
				return _solve_micro_market(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("firm", "doanhnghiep", "loinhuan", "profit"):
				return _solve_micro_firm(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("macro", "islm", "asad", "vimo"):
				return _solve_symbolic_equation_system(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction, is_macro=True)

			if fn_name in ("mult", "sonhan"):
				return _macro_multipliers(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("mmult", "sonhantien"):
				return _money_multiplier(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name == "irr":
				args = [_safe_eval_expr(a, {"Ans": cls.last_ans}) for a in _split_top_level_args(inner)]
				if len(args) < 2:
					raise ValueError("Hàm irr(CF0, CF1, ...) cần ít nhất 2 dòng tiền.")
				if not (any(c < 0 for c in args) and any(c > 0 for c in args)):
					raise ValueError("Dòng tiền tính IRR phải có ít nhất 1 dòng tiền âm (vốn đầu tư) và 1 dòng tiền dương.")
				_f_npv = lambda r: sum(cf / ((1.0 + r) ** t) for t, cf in enumerate(args))
				_irr_roots = _find_real_roots(_f_npv, low=-0.95, high=10.0, steps=2500)
				if not _irr_roots:
					raise ValueError("Không tìm thấy nghiệm IRR thực trong khoảng (-95%, 1000%).")
				_irr_pcts = [r * 100.0 for r in _irr_roots]
				_best_pct = min(_irr_pcts, key=lambda rp: abs(rp - 10.0))
				cls.last_ans = _best_pct
				if len(_irr_pcts) == 1:
					_p_s = _format_number(_irr_pcts[0], prefer_fraction=False)
					spoken = f"Tỷ suất hoàn vốn nội bộ IRR = {_p_s}%."
					visual = f"Phân tích IRR (Dòng tiền: {', '.join(_format_number(c, False) for c in args)}):\n  • IRR = {_p_s}%"
					return spoken, visual, _p_s
				_all_s = ", ".join(f"IRR{i+1} = {_format_number(rp, prefer_fraction=False)}%" for i, rp in enumerate(_irr_pcts))
				_clip_s = ", ".join(_format_number(rp, prefer_fraction=False) for rp in _irr_pcts)
				spoken = f"Cảnh báo: Dòng tiền đổi dấu nhiều lần nên có {len(_irr_pcts)} nghiệm IRR thực: {_all_s} (Nên dùng thêm tiêu chuẩn NPV hoặc MIRR)."
				visual = (
					f"Phân tích IRR (Dòng tiền không thông thường: {', '.join(_format_number(c, False) for c in args)}):\n"
					f"  • Cảnh báo: Dòng tiền đổi dấu nhiều lần ==> Tồn tại {len(_irr_pcts)} nghiệm IRR thực:\n"
					f"    {_all_s}\n"
					f"  • Khuyến nghị: Nên đối chiếu thêm bằng chỉ tiêu NPV hoặc MIRR."
				)
				return spoken, visual, _clip_s

			if fn_name in ("growth", "tangtruong", "cagr"):
				args = [_safe_eval_expr(a, {"Ans": cls.last_ans}) for a in _split_top_level_args(inner)]
				if len(args) < 2:
					raise ValueError("Cú pháp tính tốc độ tăng trưởng: growth(giá_trị_đầu, giá_trị_cuối, [số_kỳ_n = 1]).")
				v0, v1 = args[0], args[1]
				periods = args[2] if len(args) >= 3 else 1.0
				if v0 == 0 or periods <= 0:
					raise ValueError("Giá trị gốc phải khác 0 và số kỳ n phải dương.")
				total_pct = ((v1 - v0) / abs(v0)) * 100.0
				cagr_pct = (((v1 / v0) ** (1.0 / periods)) - 1.0) * 100.0 if (v1 / v0) > 0 else total_pct
				cls.last_ans = cagr_pct
				spoken = (
					f"Chênh lệch tuyệt đối = {v1 - v0:g}, Tăng trưởng tổng cộng = {total_pct:.4g}%"
					+ (f", Tốc độ tăng trưởng bình quân mỗi kỳ (CAGR qua {periods:g} kỳ) = {cagr_pct:.4g}%." if periods != 1.0 else ".")
				)
				return spoken, spoken, f"{cagr_pct:.6g}%"

			if fn_name in ("matmul", "matadd", "matsub", "matpow"):
				if "|" not in inner:
					raise ValueError(f"Hãy ngăn cách 2 đối số trong {fn_name}(A | B) bằng dấu gạch đứng '|'.")
				left_s, right_s = inner.split("|", 1)
				mat_a = _parse_matrix(left_s, ans_val=cls.last_ans)
				if fn_name == "matpow":
					power_n = int(round(float(_parse_number_or_fraction(right_s, ans_val=cls.last_ans))))
					n = len(mat_a)
					if len(mat_a[0]) != n:
						raise ValueError("Lũy thừa ma trận chỉ áp dụng cho ma trận vuông.")
					if power_n < 0:
						mat_a = _matrix_inverse(mat_a)
						power_n = -power_n
					res = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
					base = mat_a
					p = power_n
					while p > 0:
						if p % 2 == 1:
							res = [
								[sum((res[i][k] * base[k][j] for k in range(n)), Fraction(0)) for j in range(n)]
								for i in range(n)
							]
						base = [
							[sum((base[i][k] * base[k][j] for k in range(n)), Fraction(0)) for j in range(n)]
							for i in range(n)
						]
						p //= 2
					sp_m, vis_m = _format_matrix_spoken_and_visual(res, title="Ma trận lũy thừa", prefer_fraction=cls.prefer_fraction)
					clip_rows = "; ".join(", ".join(_format_fraction_cell(c, prefer_fraction=cls.prefer_fraction) for c in r) for r in res)
					return sp_m, vis_m, clip_rows

				mat_b = _parse_matrix(right_s, ans_val=cls.last_ans)
				m1, n1 = len(mat_a), len(mat_a[0])
				m2, n2 = len(mat_b), len(mat_b[0])
				if fn_name == "matmul":
					if n1 != m2:
						raise ValueError(f"Không thể nhân ma trận cấp {m1}x{n1} với ma trận cấp {m2}x{n2} (số cột A phải bằng số hàng B).")
					res = [
						[sum((mat_a[i][k] * mat_b[k][j] for k in range(n1)), Fraction(0)) for j in range(n2)]
						for i in range(m1)
					]
					title = "Tích hai ma trận A * B"
				else:
					if (m1, n1) != (m2, n2):
						raise ValueError(f"Hai ma trận phải cùng cấp (hiện tại {m1}x{n1} và {m2}x{n2}).")
					res = [
						[mat_a[i][j] + mat_b[i][j] if fn_name == "matadd" else mat_a[i][j] - mat_b[i][j] for j in range(n1)]
						for i in range(m1)
					]
					title = "Tổng A + B" if fn_name == "matadd" else "Hiệu A - B"
				sp_m, vis_m = _format_matrix_spoken_and_visual(res, title=title, prefer_fraction=cls.prefer_fraction)
				clip_rows = "; ".join(", ".join(_format_fraction_cell(c, prefer_fraction=cls.prefer_fraction) for c in r) for r in res)
				return sp_m, vis_m, clip_rows

			# --- NHÓM 2: ĐẠO HÀM, ĐẠO HÀM RIÊNG, HESSIAN & HỆ SỐ CO GIÃN ---
			if fn_name in ("diff", "daoham", "d"):
				args = _split_top_level_args(inner)
				expr_s = args[0]
				var_name = _detect_single_var_name(expr_s, default_var="x")
				sym_d = _symbolic_derivative_formula(expr_s, var=var_name, order=1, ans_val=cls.last_ans)
				sym_d2 = _symbolic_derivative_formula(expr_s, var=var_name, order=2, ans_val=cls.last_ans)
				if len(args) == 1:
					if sym_d:
						spoken = f"Đạo hàm công thức f'({var_name}) = {sym_d}" + (f", Đạo hàm cấp 2 f''({var_name}) = {sym_d2}." if sym_d2 else ".")
						visual = f"Hàm số: f({var_name}) = {expr_s}\n  • Đạo hàm cấp 1: f'({var_name}) = {sym_d}" + (f"\n  • Đạo hàm cấp 2: f''({var_name}) = {sym_d2}" if sym_d2 else "")
						return spoken, visual, sym_d
					x0 = 1.0
					d1_fn = _build_symbolic_or_numerical_1d_deriv(expr_s, var_name=var_name, order=1, ans_val=cls.last_ans)
					d1 = d1_fn(x0)
					cls.last_ans = d1
					d1_s = _format_number(d1, prefer_fraction=cls.prefer_fraction)
					spoken = f"Đạo hàm tại {var_name} = 1 bằng {d1_s} (Nhập diff(biểu thức, x0) để tính tại điểm x0 bất kỳ)."
					return spoken, spoken, d1_s

				x0 = _safe_eval_expr(args[1], {"Ans": cls.last_ans, "ans": cls.last_ans})
				order = int(round(_safe_eval_expr(args[2], {"Ans": cls.last_ans}))) if len(args) >= 3 else 1
				# Kiểm tra miền xác định của hàm gốc f(x0) trước khi tính đạo hàm (tránh tính 1/(-1) cho ln(-1))
				try:
					_fx0 = _safe_eval_expr(expr_s, {var_name: x0, "x": x0, "Ans": cls.last_ans, "ans": cls.last_ans})
					if not math.isfinite(_fx0):
						raise ValueError("not finite")
				except Exception:
					raise ValueError(
						f"Hàm số f({var_name}) = {expr_s} không xác định tại {var_name}0 = {_format_number(x0)} "
						f"(nằm ngoài miền xác định), nên không tồn tại đạo hàm tại điểm này."
					)
				dn_fn = _build_symbolic_or_numerical_1d_deriv(expr_s, var_name=var_name, order=order, ans_val=cls.last_ans)
				try:
					dn = dn_fn(x0)
					if not math.isfinite(dn):
						raise ZeroDivisionError("infinite derivative")
				except ValueError as _ve:
					if "không khả vi" in str(_ve).lower() or "không tồn tại" in str(_ve).lower():
						raise
					raise ValueError(
						f"Hàm số f({var_name}) = {expr_s} không khả vi cấp {order} tại {var_name}0 = {_format_number(x0)} "
						f"(đạo hàm không tồn tại hoặc có tiếp tuyến đứng)."
					)
				except (ZeroDivisionError, OverflowError):
					raise ValueError(
						f"Hàm số f({var_name}) = {expr_s} liên tục tại {var_name}0 = {_format_number(x0)} nhưng KHÔNG KHẢ VI "
						f"(đạo hàm cấp {order} tiến ra vô cùng / có tiếp tuyến đứng tại điểm này)."
					)
				cls.last_ans = dn
				dn_s = _format_number(dn, prefer_fraction=cls.prefer_fraction)

				if order == 1:
					d2_fn = _build_symbolic_or_numerical_1d_deriv(expr_s, var_name=var_name, order=2, ans_val=cls.last_ans)
					try:
						d2 = d2_fn(x0)
						d2_s = _format_number(d2, prefer_fraction=cls.prefer_fraction) if math.isfinite(d2) else "Không tồn tại (tiến ra vô cùng)"
					except Exception:
						d2_s = "Không tồn tại (không khả vi cấp 2)" 
					sym_part = f"Công thức f'({var_name}) = {sym_d}. " if sym_d else ""
					spoken = f"{sym_part}Tại {var_name} = {_format_number(x0)}: Đạo hàm cấp 1 f' = {dn_s}; Đạo hàm cấp 2 f'' = {d2_s}."
					visual = (
						f"Hàm số: f({var_name}) = {expr_s}\n"
						+ (f"Công thức đạo hàm: f'({var_name}) = {sym_d}\n" if sym_d else "")
						+ f"Tại {var_name}0 = {_format_number(x0)}:\n  • f'({var_name}0)  = {dn_s}\n  • f''({var_name}0) = {d2_s}"
					)
				else:
					sym_n = _symbolic_derivative_formula(expr_s, var=var_name, order=order, ans_val=cls.last_ans)
					sym_n_part = f" (Công thức cấp {order}: {sym_n})" if sym_n else ""
					spoken = f"Đạo hàm cấp {order} tại {var_name} = {_format_number(x0)} bằng {dn_s}{sym_n_part}."
					visual = spoken
				return spoken, visual, dn_s

			if fn_name in ("pdiff", "daohamrieng"):
				args = _split_top_level_args(inner)
				if len(args) < 4:
					raise ValueError("Cú pháp đạo hàm riêng: pdiff(biểu_thức_2_biến, biến_x_hoặc_y, x0, y0).")
				expr_s = args[0]
				var1, var2 = _detect_two_var_names(expr_s)
				var_target = args[1].strip()
				x0 = _safe_eval_expr(args[2], {"Ans": cls.last_ans})
				y0 = _safe_eval_expr(args[3], {"Ans": cls.last_ans})
				_, partials_fn = _build_2d_evaluator_and_partials(expr_s, var1=var1, var2=var2, ans_val=cls.last_ans)
				fx, fy, fxx, fxy, fyy = partials_fn(x0, y0)
				vt_low = var_target.lower()
				if vt_low in ("x", var1.lower(), "1"):
					val = fx
				elif vt_low in ("y", var2.lower(), "2"):
					val = fy
				elif vt_low in ("xx", f"{var1.lower()}{var1.lower()}", "11"):
					val = fxx
				elif vt_low in ("xy", "yx", f"{var1.lower()}{var2.lower()}", f"{var2.lower()}{var1.lower()}", "12", "21"):
					val = fxy
				elif vt_low in ("yy", f"{var2.lower()}{var2.lower()}", "22"):
					val = fyy
				else:
					raise ValueError(f"Biến lấy đạo hàm riêng phải là '{var1}', '{var2}', '{var1}{var1}', '{var1}{var2}' hoặc '{var2}{var2}'.")
				cls.last_ans = val
				v_s = _format_number(val, prefer_fraction=cls.prefer_fraction)
				spoken = f"Đạo hàm riêng f'_{var_target} tại ({_format_number(x0)}, {_format_number(y0)}) bằng {v_s}."
				return spoken, spoken, v_s

			if fn_name in ("hessi", "hessian", "grad"):
				args = _split_top_level_args(inner)
				if len(args) < 3:
					raise ValueError("Cú pháp tính Gradient & Hessian tại 1 điểm: hessi(biểu_thức_2_biến, x0, y0).")
				expr_s = args[0]
				var1, var2 = _detect_two_var_names(expr_s)
				x0 = _safe_eval_expr(args[1], {"Ans": cls.last_ans})
				y0 = _safe_eval_expr(args[2], {"Ans": cls.last_ans})
				f2d, partials_fn = _build_2d_evaluator_and_partials(expr_s, var1=var1, var2=var2, ans_val=cls.last_ans)
				zv = f2d(x0, y0)
				fx, fy, A, B, C = partials_fn(x0, y0)
				D = A * C - B * B
				spoken = (
					f"Tại ({_format_number(x0)}, {_format_number(y0)}): f = {_format_number(zv, cls.prefer_fraction)}, "
					f"Gradient (f'_{var1} = {_format_number(fx, cls.prefer_fraction)}, f'_{var2} = {_format_number(fy, cls.prefer_fraction)}). "
					f"Hessian: A = f''_({var1}{var1}) = {_format_number(A, cls.prefer_fraction)}, B = f''_({var1}{var2}) = {_format_number(B, cls.prefer_fraction)}, "
					f"C = f''_({var2}{var2}) = {_format_number(C, cls.prefer_fraction)}, Định thức D = AC - B^2 = {_format_number(D, cls.prefer_fraction)}."
				)
				return spoken, spoken, _format_number(D, prefer_fraction=False)

			if fn_name in ("elasticity", "cogian"):
				args = _split_top_level_args(inner)
				if len(args) < 2:
					raise ValueError("Cú pháp hệ số co giãn: elasticity(f(x), x0).")
				expr_s = args[0]
				var_name = _detect_single_var_name(expr_s, default_var="x")
				x0 = _safe_eval_expr(args[1], {"Ans": cls.last_ans})
				func = lambda v: _safe_eval_expr(expr_s, {var_name: v, "x": v, "Ans": cls.last_ans})
				y0 = func(x0)
				if abs(y0) <= 1e-14:
					raise ValueError("Giá trị hàm f(x0) = 0, không xác định hệ số co giãn.")
				d1_fn = _build_symbolic_or_numerical_1d_deriv(expr_s, var_name=var_name, order=1, ans_val=cls.last_ans)
				d1 = d1_fn(x0)
				elas = d1 * (x0 / y0)
				cls.last_ans = elas
				el_s = _format_number(elas, prefer_fraction=cls.prefer_fraction)
				spoken = (
					f"Tại {var_name}0 = {_format_number(x0)}: f({var_name}0) = {_format_number(y0, cls.prefer_fraction)}, "
					f"f'({var_name}0) = {_format_number(d1, cls.prefer_fraction)}, Hệ số co giãn epsilon = f'({var_name}0)*{var_name}0/f({var_name}0) = {el_s}."
				)
				return spoken, spoken, _format_number(elas, prefer_fraction=False)

			# --- NHÓM 3: TÍCH PHÂN XÁC ĐỊNH & TỔNG SIGMA ---
			if fn_name in ("int", "tichphan", "integral"):
				args = _split_top_level_args(inner)
				if len(args) < 3:
					raise ValueError("Cú pháp tích phân xác định: int(biểu_thức_theo_x, cận_dưới_a, cận_trên_b).")
				expr_s = args[0]
				var_name = _detect_single_var_name(expr_s, default_var="x")
				a = _safe_eval_expr(args[1], {"Ans": cls.last_ans, "ans": cls.last_ans})
				b = _safe_eval_expr(args[2], {"Ans": cls.last_ans, "ans": cls.last_ans})
				# Nếu là đa thức trên đoạn hữu hạn [a, b]: tính nguyên hàm phân số chính xác tuyệt đối!
				poly_c = _extract_exact_poly_coeffs(expr_s, var_name=var_name, ans_val=cls.last_ans)
				if poly_c is not None and math.isfinite(a) and math.isfinite(b):
					fa = _to_exact_fraction(a)
					fb = _to_exact_fraction(b)
					if fa is not None and fb is not None:
						exact_int = sum(
							(poly_c[k] / Fraction(k + 1)) * (fb ** (k + 1) - fa ** (k + 1))
							for k in range(len(poly_c))
						)
						cls.last_ans = float(exact_int)
						res_s = _format_number(exact_int, prefer_fraction=cls.prefer_fraction)
						spoken = f"Tích phân của {expr_s} từ {_format_number(a)} đến {_format_number(b)} bằng {res_s}."
						visual = f"∫ f({var_name}) d{var_name} trên [{_format_number(a)}, {_format_number(b)}] với f({var_name}) = {expr_s}:\n  Kết quả chính xác = {res_s}"
						return spoken, visual, _format_fraction_cell(exact_int, prefer_fraction=cls.prefer_fraction)

				func = lambda v: _safe_eval_expr(expr_s, {var_name: v, "x": v, "Ans": cls.last_ans, "ans": cls.last_ans})
				res = _adaptive_definite_integral(func, a, b)
				cls.last_ans = res
				res_s = _format_number(res, prefer_fraction=cls.prefer_fraction)
				spoken = f"Tích phân của {expr_s} từ {_format_number(a)} đến {_format_number(b)} bằng {res_s}."
				visual = f"∫ f({var_name}) d{var_name} trên [{_format_number(a)}, {_format_number(b)}] với f({var_name}) = {expr_s}:\n  Kết quả = {res_s}"
				return spoken, visual, res_s

			if fn_name in ("sum", "sigma", "tong"):
				args = _split_top_level_args(inner)
				if len(args) < 3:
					raise ValueError("Cú pháp tổng Sigma: sum(biểu_thức_theo_x, từ_a, đến_b).")
				expr_s = args[0]
				var_name = _detect_single_var_name(expr_s, default_var="x")
				a_i = int(round(_safe_eval_expr(args[1], {"Ans": cls.last_ans})))
				b_raw = _safe_eval_expr(args[2], {"Ans": cls.last_ans})
				b_i = a_i + 2000 if math.isinf(b_raw) else int(round(b_raw))
				if b_i < a_i:
					raise ValueError("Cận trên b phải lớn hơn hoặc bằng cận dưới a.")
				total = sum(
					_safe_eval_expr(expr_s, {var_name: float(k), "x": float(k), "k": float(k), "n": float(k), "Ans": cls.last_ans})
					for k in range(a_i, b_i + 1)
				)
				cls.last_ans = total
				t_s = _format_number(total, prefer_fraction=cls.prefer_fraction)
				spoken = f"Tổng Sigma của {expr_s} từ {a_i} đến {'+∞' if math.isinf(b_raw) else b_i} bằng {t_s}."
				return spoken, spoken, _format_number(total, prefer_fraction=False)

			# --- NHÓM 4: TỐI ƯU HÓA HÀM 1 BIẾN, 2 BIẾN & LAGRANGE ---
			if fn_name in ("opt2d", "cuctri2bien", "toiuu2bien"):
				args = _split_top_level_args(inner)
				return _optimize_2d_function(args[0], ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("lagrange", "cuctridieukien"):
				args = _split_top_level_args(inner)
				if len(args) < 2:
					raise ValueError("Cú pháp Nhân tử Lagrange: lagrange(hàm_mục_tiêu_f(x,y), điều_kiện_g(x,y) = c).")
				return _optimize_lagrange_2d(args[0], args[1], ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("opt", "toiuu", "cuctri", "gtln", "gtnn", "max", "min"):
				args = _split_top_level_args(inner)
				expr_s = args[0]
				prep_e = _preprocess_math_expr(expr_s)
				cands_2d: list[str] = []
				for m_tok in re.finditer(r"\b([a-zA-Z_][a-zA-Z0-9_]*)\b(?!\s*\()", prep_e):
					tk = m_tok.group(1)
					if tk not in _ALWAYS_CONST_NAMES and tk not in _USER_VARIABLES and tk not in cands_2d:
						cands_2d.append(tk)

				if fn_name in ("max", "min") and len(cands_2d) == 0:
					nums = [_safe_eval_expr(a, {"Ans": cls.last_ans, "ans": cls.last_ans}) for a in args]
					val = max(nums) if fn_name == "max" else min(nums)
					cls.last_ans = val
					fmt_s = _format_number(val, prefer_fraction=cls.prefer_fraction)
					return f"Bằng {fmt_s}", f"{q_clean} = {fmt_s}", _format_number(val, prefer_fraction=False)

				if len(cands_2d) >= 2 and len(args) == 1:
					return _optimize_2d_function(expr_s, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

				low = _safe_eval_expr(args[1], {"Ans": cls.last_ans}) if len(args) >= 2 else None
				high = _safe_eval_expr(args[2], {"Ans": cls.last_ans}) if len(args) >= 3 else None
				mode_type = "max" if fn_name in ("max", "gtln") else ("min" if fn_name in ("min", "gtnn") else "opt")
				return _optimize_1d_function(
					expr_s,
					low=low,
					high=high,
					ans_val=cls.last_ans,
					prefer_fraction=cls.prefer_fraction,
					mode=mode_type,
					has_explicit_bounds=(len(args) >= 3),
				)

			# --- NHÓM 4B: SỐ PHỨC, BẤT PHƯƠNG TRÌNH & BẢNG GIÁ TRỊ TABLE ---
			if fn_name in ("complex", "cplx", "sophuc", "polar", "cuc", "rect", "daiso", "conj", "arg", "argd", "re", "im"):
				return _solve_complex_command(q_clean, fn_name=fn_name, inner=inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("ineq", "bpt", "batphuongtrinh"):
				return _solve_inequality_1d(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("table", "banggiatri"):
				return _generate_function_table(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			# --- NHÓM 5: GIẢI PHƯƠNG TRÌNH 1 ẨN (ĐA THỨC CHÍNH XÁC BỘI & PHI TUYẾN) ---
			if fn_name in ("solve", "giaipt", "pt"):
				args = _split_top_level_args(inner)
				eq_s = args[0]
				low = _safe_eval_expr(args[1], {"Ans": cls.last_ans}) if len(args) >= 2 else None
				high = _safe_eval_expr(args[2], {"Ans": cls.last_ans}) if len(args) >= 3 else None
				if "=" in eq_s:
					lhs, rhs = eq_s.split("=", 1)
					expr_s = f"({lhs.strip()}) - ({rhs.strip()})"
				else:
					expr_s = eq_s
				var_name = _detect_single_var_name(expr_s, default_var="x")

				# Ưu tiên giải đa thức chính xác kèm độ bội (và bắt đồng nhất thức 0 = 0 / vô nghiệm c = 0)
				poly_c = _extract_exact_poly_coeffs(expr_s, var_name=var_name, ans_val=cls.last_ans)
				if poly_c is not None and _poly_deg(poly_c) == 0:
					if poly_c[0] == 0:
						msg = f"Phương trình {eq_s} là đồng nhất thức (0 = 0), có VÔ SỐ NGHIỆM (đúng với mọi {var_name} ∈ ℝ)."
						return msg, msg, "ℝ"
					msg = f"Phương trình {eq_s} VÔ NGHIỆM trên ℝ."
					return msg, msg, ""
				if poly_c is not None and _poly_deg(poly_c) >= 1:
					rm_list = _solve_poly_all_real_roots(poly_c)
					if low is not None and high is not None:
						lo, hi = min(low, high), max(low, high)
						rm_list = [(r, m) for r, m in rm_list if lo - 1e-9 <= r <= hi + 1e-9]
					if not rm_list:
						if _poly_deg(poly_c) == 2 and low is None and high is None:
							a_q, b_q, c_q = float(poly_c[2]), float(poly_c[1]), float(poly_c[0])
							disc_q = b_q * b_q - 4.0 * a_q * c_q
							if disc_q < 0:
								re_p = -b_q / (2.0 * a_q)
								im_p = abs(math.sqrt(-disc_q) / (2.0 * a_q))
								re_s = _format_number(re_p, prefer_fraction=cls.prefer_fraction)
								im_s = _format_number(im_p, prefer_fraction=cls.prefer_fraction)
								c_pair = f"± {im_s}*i" if abs(re_p) <= 1e-12 else f"{re_s} ± {im_s}*i"
								msg = f"Phương trình không có nghiệm thực trên ℝ. Hai nghiệm phức liên hợp: {var_name} = {c_pair}."
								return msg, msg, c_pair
						rng_msg = f"trên đoạn [{low:g}, {high:g}]" if (low is not None and high is not None) else "trên ℝ"
						msg = f"Phương trình không có nghiệm thực {rng_msg}."
						return msg, msg, ""
					cls.last_ans = rm_list[0][0]
					if len(rm_list) == 1:
						r0, m0 = rm_list[0]
						m_note = f" (nghiệm kép / bội {m0})" if m0 == 2 else (f" (nghiệm bội {m0})" if m0 > 2 else "")
						r_str = f"{var_name} = {_format_number(r0, prefer_fraction=cls.prefer_fraction)}{m_note}"
						spoken = f"Phương trình có nghiệm thực: {r_str}."
						visual = f"Phương trình: {eq_s}\nNghiệm thực: {r_str}"
						return spoken, visual, _format_number(r0, prefer_fraction=False)
					r_strs: list[str] = []
					for idx, (r, m) in enumerate(rm_list, start=1):
						m_note = f" (nghiệm kép)" if m == 2 else (f" (bội {m})" if m > 2 else "")
						r_strs.append(f"{var_name}{idx} = {_format_number(r, prefer_fraction=cls.prefer_fraction)}{m_note}")
					spoken = f"Tìm thấy {len(rm_list)} nghiệm thực: " + ", ".join(r_strs) + "."
					visual = f"Phương trình: {eq_s}\nSố nghiệm thực phân biệt: {len(rm_list)}\n  " + "\n  ".join(r_strs)
					clip_s = ", ".join(_format_number(r, prefer_fraction=False) for r, _ in rm_list)
					return spoken, visual, clip_s

				func = lambda v: _safe_eval_expr(expr_s, {var_name: v, "x": v, "Ans": cls.last_ans, "ans": cls.last_ans})
				# Kiểm tra đồng nhất thức phi đa thức (ví dụ sin(x)^2 + cos(x)^2 = 1)
				_id_probes = (-13.719, -5.231, -1.41421, -0.371, 0.71828, 1.73205, 3.14159, 8.615, 21.473)
				_id_ok = 0
				_id_zero = 0
				for _pv in _id_probes:
					try:
						_fv = func(_pv)
						if math.isfinite(_fv):
							_id_ok += 1
							if abs(_fv) <= 1e-11:
								_id_zero += 1
					except Exception:
						pass
				if _id_ok >= 5 and _id_zero == _id_ok:
					msg = f"Phương trình {eq_s} là đồng nhất thức, có VÔ SỐ NGHIỆM (đúng với mọi {var_name} thuộc tập xác định)."
					return msg, msg, "ℝ"

				raw_roots = _find_real_roots_smart(func, low=low, high=high, steps=2400, expr_str=expr_s, var_name=var_name, ans_val=cls.last_ans)
				# Lọc bỏ nghiệm ngoại lai / điểm gián đoạn khử được làm mẫu số bằng 0
				_den_exprs: list[str] = []
				try:
					_prep_s = _preprocess_math_expr(expr_s)
					_tree_s = ast.parse(_prep_s, mode="eval")
					_dn_list, _ = _ast_collect_denominators_and_abs(_tree_s, var_name)
					if hasattr(ast, "unparse"):
						_den_exprs = [ast.unparse(_dn) for _dn in _dn_list]
				except Exception:
					_den_exprs = []
				roots: list[float] = []
				for _r in raw_roots:
					try:
						_chk = func(_r)
						if not math.isfinite(_chk) or abs(_chk) > 1e-4:
							continue
						_bad_den = False
						for _de in _den_exprs:
							_dv = _safe_eval_expr(_de, {var_name: _r, "x": _r, "Ans": cls.last_ans, "ans": cls.last_ans})
							if abs(_dv) <= 1e-7:
								_bad_den = True
								break
						if not _bad_den:
							roots.append(_r)
					except Exception:
						continue
				# Nếu biểu thức có chứa abs(...) hoặc có nhiều nghiệm trên đoạn phẳng (ví dụ |x-1| + |x-3| = 2),
				# kiểm tra các điểm gãy của abs(...) và gộp các đoạn phẳng mà f(x) == 0 trên toàn đoạn.
				_abs_break_roots: list[float] = []
				try:
					_prep_ab = _preprocess_math_expr(expr_s)
					_tree_ab = ast.parse(_prep_ab, mode="eval")
					_, _abs_nodes = _ast_collect_denominators_and_abs(_tree_ab, var_name)
					if _abs_nodes and hasattr(ast, "unparse"):
						for _an in _abs_nodes:
							_asub = ast.unparse(_an)
							_apoly = _extract_exact_poly_coeffs(_asub, var_name=var_name, ans_val=cls.last_ans)
							_acands = [r for r, _ in _solve_poly_all_real_roots(_apoly)] if (_apoly is not None and _poly_deg(_apoly) >= 1) else _find_real_roots_smart(lambda v, se=_asub: _safe_eval_expr(se, {var_name: v, "x": v, "Ans": cls.last_ans}))
							for _ar in _acands:
								if (low is None or high is None or (min(low, high) - 1e-9 <= _ar <= max(low, high) + 1e-9)):
									if abs(func(_ar)) <= 1e-7:
										_abs_break_roots.append(_ar)
				except Exception:
					pass
				for _abr in _abs_break_roots:
					if not any(abs(_abr - ex) <= 1e-5 for ex in roots):
						roots.append(_abr)
				roots.sort()

				if len(roots) >= 2:
					_flat_intervals: list[tuple[float, float]] = []
					_isolated_roots: list[float] = []
					_in_flat = [False] * len(roots)
					for _idx_r in range(len(roots) - 1):
						_ra, _rb = roots[_idx_r], roots[_idx_r + 1]
						if _rb - _ra > 1e-6:
							_p1 = _ra + 0.25 * (_rb - _ra)
							_p2 = 0.5 * (_ra + _rb)
							_p3 = _ra + 0.75 * (_rb - _ra)
							try:
								_v1, _v2, _v3 = func(_p1), func(_p2), func(_p3)
								_is_mono_tail = (
									(_v1 * _v2 > 0 and _v2 * _v3 > 0)
									and (abs(_v1) > abs(_v2) * 1.05 > abs(_v3) * 1.1 or abs(_v3) > abs(_v2) * 1.05 > abs(_v1) * 1.1)
								)
								if (not _is_mono_tail) and abs(_v1) <= 1e-12 and abs(_v2) <= 1e-12 and abs(_v3) <= 1e-12:
									if _flat_intervals and abs(_flat_intervals[-1][1] - _ra) <= 1e-5:
										_flat_intervals[-1] = (_flat_intervals[-1][0], _rb)
									else:
										_flat_intervals.append((_ra, _rb))
									_in_flat[_idx_r] = True
									_in_flat[_idx_r + 1] = True
							except Exception:
								pass
					if _flat_intervals:
						for _idx_r, _rv in enumerate(roots):
							if not _in_flat[_idx_r]:
								_isolated_roots.append(_rv)
						_sol_parts: list[str] = []
						for _fa, _fb in _flat_intervals:
							_fa_s = _format_number(_fa, prefer_fraction=cls.prefer_fraction)
							_fb_s = _format_number(_fb, prefer_fraction=cls.prefer_fraction)
							# Kiểm tra mở rộng ra -inf hoặc +inf
							_left_inf = (low is None and abs(func(_fa - 1.0)) <= 1e-9 and abs(func(_fa - 17.3)) <= 1e-9)
							_right_inf = (high is None and abs(func(_fb + 1.0)) <= 1e-9 and abs(func(_fb + 17.3)) <= 1e-9)
							if _left_inf and _right_inf:
								_sol_parts.append("(-∞; +∞)")
							elif _left_inf:
								_sol_parts.append(f"(-∞; {_fb_s}]")
							elif _right_inf:
								_sol_parts.append(f"[{_fa_s}; +∞)")
							else:
								_sol_parts.append(f"[{_fa_s}; {_fb_s}]")
						for _ir in _isolated_roots:
							_sol_parts.append("{" + _format_number(_ir, prefer_fraction=cls.prefer_fraction) + "}")
						_sol_union = " ∪ ".join(_sol_parts)
						cls.last_ans = _flat_intervals[0][0]
						spoken = f"Phương trình nghiệm đúng với mọi {var_name} thuộc tập nghiệm S = {_sol_union} (vô số nghiệm trên đoạn)."
						visual = f"Phương trình: {eq_s}\nTập nghiệm: S = {_sol_union} (vô số nghiệm trên đoạn)"
						return spoken, visual, _sol_union

				if not roots:
					rng_msg = f"trên đoạn [{low:g}, {high:g}]" if (low is not None and high is not None) else "trên ℝ"
					msg = f"Phương trình không có nghiệm thực {rng_msg}."
					return msg, msg, ""
				cls.last_ans = roots[0]
				if len(roots) == 1:
					r_str = f"{var_name} = {_format_number(roots[0], prefer_fraction=cls.prefer_fraction)}"
					spoken = f"Phương trình có nghiệm thực: {r_str}."
					visual = f"Phương trình: {eq_s}\nNghiệm thực: {r_str}"
					return spoken, visual, _format_number(roots[0], prefer_fraction=False)
				if len(roots) > 12:
					near_roots = sorted(roots, key=lambda r: (abs(r), r))[:10]
					near_roots.sort()
					r_strs = [f"{var_name}{i+1} = {_format_number(r, prefer_fraction=cls.prefer_fraction)}" for i, r in enumerate(near_roots)]
					spoken = (
						f"Phương trình có nhiều nghiệm (tìm thấy {len(roots)} nghiệm, có thể là phương trình tuần hoàn). "
						f"10 nghiệm gần 0 nhất: " + ", ".join(r_strs) + ". Hãy dùng solve(pt, a, b) để tìm trong đoạn cụ thể."
					)
					visual = (
						f"Phương trình: {eq_s}\nTìm thấy {len(roots)} nghiệm thực (hiển thị 10 nghiệm gần 0 nhất; dùng solve(pt, a, b) để giới hạn khoảng):\n  "
						+ "\n  ".join(r_strs)
					)
					clip_s = ", ".join(_format_number(r, prefer_fraction=False) for r in near_roots)
					return spoken, visual, clip_s
				r_strs = [f"{var_name}{i+1} = {_format_number(r, prefer_fraction=cls.prefer_fraction)}" for i, r in enumerate(roots)]
				spoken = f"Tìm thấy {len(roots)} nghiệm thực: " + ", ".join(r_strs) + "."
				visual = f"Phương trình: {eq_s}\nSố nghiệm thực: {len(roots)}\n  " + "\n  ".join(r_strs)
				clip_s = ", ".join(_format_number(r, prefer_fraction=False) for r in roots)
				return spoken, visual, clip_s

			# --- NHÓM 6: XÁC SUẤT THỐNG KÊ, BAYES, BNN RỜI RẠC, HỒI QUY, ƯỚC LƯỢNG & KIỂM ĐỊNH ---
			if fn_name in ("bayes",):
				return _evaluate_bayes_theorem(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("rv", "bnn"):
				return _evaluate_discrete_rv(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("stat", "thongke"):
				return _evaluate_descriptive_stats(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("reg", "hoiquy", "tuongquan"):
				return _evaluate_linear_regression(inner, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

			if fn_name in ("binom", "nhithuc"):
				args = [_safe_eval_expr(a, {"Ans": cls.last_ans}) for a in _split_top_level_args(inner)]
				if len(args) < 3:
					raise ValueError("Cú pháp phân phối Nhị thức B(n, p): binom(n, p, k) hoặc binom(n, p, a, b).")
				n_i, p_f, k_i = int(round(args[0])), float(args[1]), int(round(args[2]))
				if len(args) >= 4:
					b_i = int(round(args[3]))
					prob = _binom_cdf_range(n_i, p_f, k_i, b_i)
					cls.last_ans = prob
					spoken = (
						f"Phân phối Nhị thức B(n={n_i}, p={p_f:g}): Xác suất P({k_i} <= X <= {b_i}) = {prob:.6g}. "
						f"Kỳ vọng E(X) = n*p = {n_i*p_f:g}, Phương sai V(X) = n*p*q = {n_i*p_f*(1-p_f):.6g}."
					)
					return spoken, spoken, f"{prob:.6g}"
				pmf_v = _binom_pmf(n_i, p_f, k_i)
				cdf_le = _binom_cdf_range(n_i, p_f, 0, k_i)
				cdf_ge = _binom_cdf_range(n_i, p_f, k_i, n_i)
				cls.last_ans = pmf_v
				spoken = (
					f"Phân phối Nhị thức B(n={n_i}, p={p_f:g}): P(X = {k_i}) = {pmf_v:.6g}; "
					f"P(X <= {k_i}) = {cdf_le:.6g}; P(X >= {k_i}) = {cdf_ge:.6g}. "
					f"Kỳ vọng E(X) = {n_i*p_f:g}, Phương sai V(X) = {n_i*p_f*(1-p_f):.6g}."
				)
				return spoken, spoken, f"{pmf_v:.6g}"

			if fn_name in ("poisson",):
				args = [_safe_eval_expr(a, {"Ans": cls.last_ans}) for a in _split_top_level_args(inner)]
				if len(args) < 2:
					raise ValueError("Cú pháp phân phối Poisson P(lambda): poisson(lambda, k) hoặc poisson(lambda, a, b).")
				lam_f, k_i = float(args[0]), int(round(args[1]))
				if len(args) >= 3:
					b_i = int(round(args[2]))
					prob = _poisson_cdf_range(lam_f, k_i, b_i)
					cls.last_ans = prob
					spoken = f"Phân phối Poisson(lambda = {lam_f:g}): P({k_i} <= X <= {b_i}) = {prob:.6g}."
					return spoken, spoken, f"{prob:.6g}"
				pmf_v = _poisson_pmf(lam_f, k_i)
				cdf_le = _poisson_cdf_range(lam_f, 0, k_i)
				cls.last_ans = pmf_v
				spoken = (
					f"Phân phối Poisson(lambda = {lam_f:g}): P(X = {k_i}) = {pmf_v:.6g}; "
					f"P(X <= {k_i}) = {cdf_le:.6g}; P(X >= {k_i}) = {max(0.0, 1.0 - _poisson_cdf_range(lam_f, 0, k_i - 1)):.6g}."
				)
				return spoken, spoken, f"{pmf_v:.6g}"

			if fn_name in ("hyper", "sieuboi"):
				args = [_safe_eval_expr(a, {"Ans": cls.last_ans}) for a in _split_top_level_args(inner)]
				if len(args) < 4:
					raise ValueError("Cú pháp phân phối Siêu bội: hyper(tổng_N, số_chính_phẩm_K, số_lấy_ra_n, k).")
				big_n, big_k, n_i, k_i = int(round(args[0])), int(round(args[1])), int(round(args[2])), int(round(args[3]))
				pmf_v = _hyper_pmf(big_n, big_k, n_i, k_i)
				cls.last_ans = pmf_v
				p_r = big_k / big_n
				ex = n_i * p_r
				vx = n_i * p_r * (1.0 - p_r) * ((big_n - n_i) / (big_n - 1)) if big_n > 1 else 0.0
				spoken = (
					f"Phân phối Siêu bội H(N={big_n}, K={big_k}, n={n_i}): P(X = {k_i}) = {_format_number(pmf_v, cls.prefer_fraction)}. "
					f"Kỳ vọng E(X) = {_format_number(ex, cls.prefer_fraction)}, Phương sai V(X) = {_format_number(vx, cls.prefer_fraction)}."
				)
				return spoken, spoken, f"{pmf_v:.6g}"

			if fn_name in ("ci_mean", "uocluong_tb"):
				return _confidence_interval_mean(inner, ans_val=cls.last_ans)

			if fn_name in ("ci_prop", "uocluong_tyle"):
				return _confidence_interval_prop(inner, ans_val=cls.last_ans)

			if fn_name in ("ci_var", "uocluong_ps"):
				return _confidence_interval_var(inner, ans_val=cls.last_ans)

			if fn_name in ("comau_tb", "samplesize_mean"):
				return _sample_size_mean(inner, ans_val=cls.last_ans)

			if fn_name in ("comau_tyle", "samplesize_prop"):
				return _sample_size_prop(inner, ans_val=cls.last_ans)

			if fn_name in ("test_mean", "kiemdinh_tb"):
				return _hypothesis_test_mean(inner, ans_val=cls.last_ans)

			if fn_name in ("test_prop", "kiemdinh_tyle"):
				return _hypothesis_test_prop(inner, ans_val=cls.last_ans)

			if fn_name in ("test_var", "kiemdinh_ps"):
				return _hypothesis_test_var(inner, ans_val=cls.last_ans)

			if fn_name in ("test_2mean", "kiemdinh_2tb"):
				return _hypothesis_test_2mean(inner, ans_val=cls.last_ans)

			if fn_name in ("test_2prop", "kiemdinh_2tyle"):
				return _hypothesis_test_2prop(inner, ans_val=cls.last_ans)

			if fn_name in ("test_2var", "kiemdinh_2ps"):
				return _hypothesis_test_2var(inner, ans_val=cls.last_ans)

		if re.search(r"(<=|>=|<|>)", q_clean):
			return _solve_inequality_1d(q_clean, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

		if "∠" in q_clean or re.search(r"(?:\d|\b)i\b", q_clean):
			return _solve_complex_command(q_clean, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)

		if "=" in q_clean and "==" not in q_clean:
			if ";" in q_clean or "\n" in q_clean:
				return _solve_symbolic_equation_system(q_clean, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction, is_macro=True)
			# Kiểm tra nếu người dùng gán biến dạng `A := 125` hoặc `store(A, 125)`
			if ":=" in q_clean:
				vn, rhs_s = q_clean.split(":=", 1)
				vn_c = vn.strip()
				if re.match(r"^[a-zA-Z_][a-zA-Z0-9_]*$", vn_c):
					val_v = _safe_eval_expr(rhs_s, {"Ans": cls.last_ans, "ans": cls.last_ans})
					_USER_VARIABLES[vn_c] = val_v
					cls.last_ans = val_v
					v_fmt = _format_number(val_v, cls.prefer_fraction)
					return f"Đã lưu biến {vn_c} = {v_fmt}.", f"{vn_c} := {v_fmt}", v_fmt
			return cls._dispatch(f"solve({q_clean})")

		if ";" in q_clean and not m_func:
			mat = _parse_matrix(q_clean, ans_val=cls.last_ans)
			m, n = len(mat), len(mat[0])
			if m == n:
				det_v = _matrix_determinant(mat)
				_, rk, _ = _matrix_rref_and_rank(mat)
				cls.last_ans = float(det_v)
				det_s = _format_fraction_cell(det_v, prefer_fraction=cls.prefer_fraction)
				if det_v != 0:
					inv_m = _matrix_inverse(mat)
					sp_inv, vis_inv = _format_matrix_spoken_and_visual(inv_m, title="Ma trận nghịch đảo A^(-1)", prefer_fraction=cls.prefer_fraction)
					spoken = f"Ma trận vuông cấp {n}: Định thức det(A) = {det_s}, Hạng r(A) = {rk}. {sp_inv}"
					visual = f"Phân tích nhanh Ma trận vuông cấp {n}x{n}:\n  • Định thức det(A) = {det_s}\n  • Hạng r(A) = {rk}\n\n{vis_inv}"
					clip_rows = "; ".join(", ".join(_format_fraction_cell(c, prefer_fraction=cls.prefer_fraction) for c in r) for r in inv_m)
					return spoken, visual, clip_rows
				spoken = f"Ma trận vuông cấp {n}: Định thức det(A) = 0 (suy biến, không có nghịch đảo), Hạng r(A) = {rk}."
				return spoken, spoken, "0"
			if n == m + 1:
				return _solve_linear_system(mat, prefer_fraction=cls.prefer_fraction)
			rref_m, rk, _ = _matrix_rref_and_rank(mat)
			sp_r, vis_r = _format_matrix_spoken_and_visual(rref_m, title=f"Ma trận bậc thang rút gọn (Hạng = {rk})", prefer_fraction=cls.prefer_fraction)
			return sp_r, vis_r, str(rk)

		try:
			val = _safe_eval_expr(q_clean, {"Ans": cls.last_ans, "ans": cls.last_ans})
		except ValueError as math_err:
			if "domain" in str(math_err).lower():
				return _solve_complex_command(q_clean, ans_val=cls.last_ans, prefer_fraction=cls.prefer_fraction)
			raise
		cls.last_ans = val
		fmt_s = _format_number(val, prefer_fraction=cls.prefer_fraction)
		spoken = f"Bằng {fmt_s}"
		visual = f"Biểu thức: {q_clean}\nKết quả  : {fmt_s}"
		clip_str = _format_fraction_cell(_to_exact_fraction(val), prefer_fraction=cls.prefer_fraction) if (cls.prefer_fraction and _to_exact_fraction(val) is not None) else f"{val:.10g}"
		return spoken, visual, clip_str


# ---------------------------------------------------------------------------
# 10. Giao Diện Máy Tính Cầm Tay Khoa Học Casio FX-NVDA v3.2.5 Pro (wxPython Dialog)
# ---------------------------------------------------------------------------
_MODES = [
	("1. Tính Biểu Thức, Phân Số, Tổ Hợp C(n,k) & Chỉnh Hợp P(n,k) (CALC)", "sqrt(25) + 3/4 + C(10, 3) + P(5, 2)"),
	("2. Ma Trận: Nghịch Đảo, Định Thức, Phụ Hợp, Hạng, Trị Riêng, Sylvester (INV/DET/EIGEN/QFORM)", "inv(1 2; 3 4)"),
	("3. Mô Hình Input-Output Leontief (LEONTIEF)", "leontief(0.2 0.3; 0.4 0.1 | 100 200)"),
	("4. Giải Phương Trình & Hệ Phương Trình Tuyến Tính (SOLVE / LINSOLVE)", "linsolve(2 1 5; 1 -1 1)"),
	("5. Đạo Hàm Công Thức AST, Đạo Hàm Riêng, Hessian & Co Giãn (DIFF / PDIFF / HESSI / ELASTICITY)", "diff(x^3 - 6*x^2 + 9*x + 2)"),
	("6. Tích Phân Xác Định, Suy Rộng & Tổng Sigma (INT / SUM)", "int(x^2 + 2*x, 0, 3)"),
	("7. Cực Trị Hàm 1 Biến & GTLN/GTNN Trên Đoạn (OPT / MAX / MIN)", "max(-x^3 + 3*x^2 + 9*x - 2, 0, 4)"),
	("8. Cực Trị Hàm 2 Biến & Nhân Tử Lagrange (OPT2D / LAGRANGE — Hỗ trợ x,y / Q1,Q2 / K,L)", "lagrange((K^0.4)*(L^0.6), 4*K + 2*L = 120)"),
	("9. Kinh Tế Vi Mô: Cân Bằng Cung Cầu, Thặng Dư CS/PS, Thuế & DWL (MARKET)", "market(Qd = 100 - 2*P; Qs = -20 + 4*P; t = 6)"),
	("10. Kinh Tế Vi Mô: Tối Ưu Lợi Nhuận Doanh Nghiệp, Hòa Vốn & Đóng Cửa (FIRM)", "firm(P = 120 - 2*Q; TC = Q^2 + 20*Q + 100)"),
	("11. Kinh Tế Vĩ Mô & Tài Chính: Hệ IS-LM/AS-AD, Số Nhân, NPV, IRR, CAGR (MACRO/MULT/MMULT/IRR)", "macro(Y = C + I + G; C = 100 + 0.75*(Y - T); T = 40 + 0.2*Y; I = 150; G = 200)"),
	("12. Xác Suất: Bayes, BNN Rời Rạc, Nhị Thức, Poisson, Chuẩn, Laplace, Tra Bảng t/Chi2/F", "bayes(0.4 0.35 0.25 | 0.02 0.03 0.04)"),
	("13. Thống Kê Bảng Tần Số & Hồi Quy Tuyến Tính (STAT / REG)", "stat(10 12 15 20 | 5 12 18 5)"),
	("14. Ước Lượng, Cỡ Mẫu & Kiểm Định 1 Mẫu / 2 Mẫu Kèm P-value (CI_MEAN / TEST_MEAN / TEST_2MEAN)", "test_mean(48.5, 50, 4.2, 25, 0.05)"),
	("15. Số Phức (a+bi, Dạng Cực POLAR / RECT / CONJ / ARG)", "(3 + 4*i) * (1 - 2*i)"),
	("16. Giải Bất Phương Trình & Bảng Giá Trị (INEQ / TABLE)", "ineq((x - 1)/(x - 2) >= 0)"),
]

if wx is not None:

	class CasioCalculatorDialog(wx.Dialog):
		_instance: CasioCalculatorDialog | None = None

		@classmethod
		def show_calculator(cls) -> None:
			if cls._instance is not None:
				try:
					cls._instance.Raise()
					cls._instance.inputEdit.SetFocus()
					return
				except Exception:
					cls._instance = None

			parent = getattr(gui, "mainFrame", None)
			dlg = cls(parent)
			cls._instance = dlg
			dlg.Show()
			dlg.Raise()
			dlg.inputEdit.SetFocus()

		def __init__(self, parent):
			super().__init__(
				parent,
				title=_("Máy Tính Cầm Tay Khoa Học Casio FX-NVDA v3.2.5 Pro (Toán Cao Cấp - Vi Mô/Vĩ Mô - Thống Kê)"),
				style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER,
				size=(760, 580),
			)
			self.current_mode_idx = 0

			mainSizer = wx.BoxSizer(wx.VERTICAL)
			sHelper = guiHelper.BoxSizerHelper(self, orientation=wx.VERTICAL)

			mode_labels = [m[0] for m in _MODES]
			self.modeChoice = sHelper.addLabeledControl(
				_("Chế độ toán học (&M - F3: đổi chế độ, F4: chèn mẫu, F5: chép lời giải chi tiết):"),
				wx.Choice,
				choices=mode_labels,
			)
			self.modeChoice.SetSelection(0)
			self.modeChoice.Bind(wx.EVT_CHOICE, self.onModeChanged)

			self.inputEdit = sHelper.addLabeledControl(
				_("Nhập biểu thức, ma trận, bài toán vi mô/vĩ mô hoặc thống kê (&E - Enter để tính):"),
				wx.TextCtrl,
				style=wx.TE_PROCESS_ENTER,
			)
			self.inputEdit.Bind(wx.EVT_TEXT_ENTER, self.onCalculate)

			btnSizer = wx.BoxSizer(wx.HORIZONTAL)
			self.calcBtn = wx.Button(self, label=_("Tính kết quả (&Enter)"))
			self.calcBtn.Bind(wx.EVT_BUTTON, self.onCalculate)
			btnSizer.Add(self.calcBtn, 0, wx.RIGHT, 6)

			self.sdBtn = wx.Button(self, label=_("Phân số <=> Thập phân (&S / F2)"))
			self.sdBtn.Bind(wx.EVT_BUTTON, self.onToggleSD)
			btnSizer.Add(self.sdBtn, 0, wx.RIGHT, 6)

			self.templateBtn = wx.Button(self, label=_("Chèn mẫu (F4)"))
			self.templateBtn.Bind(wx.EVT_BUTTON, self.onInsertTemplate)
			btnSizer.Add(self.templateBtn, 0, wx.RIGHT, 6)

			self.copyFullBtn = wx.Button(self, label=_("Chép lời giải chi tiết (F5)"))
			self.copyFullBtn.Bind(wx.EVT_BUTTON, self.onCopyFullSolution)
			btnSizer.Add(self.copyFullBtn, 0, wx.RIGHT, 6)

			self.clearBtn = wx.Button(self, label=_("Xóa ô nhập (&L)"))
			self.clearBtn.Bind(wx.EVT_BUTTON, self.onClearInput)
			btnSizer.Add(self.clearBtn, 0)

			sHelper.addItem(btnSizer)

			self.resultEdit = sHelper.addLabeledControl(
				_("Kết quả & lời giải chi tiết (&K - Bấm F6 để nghe đọc toàn bộ từng dòng):"),
				wx.TextCtrl,
				style=wx.TE_MULTILINE | wx.TE_READONLY,
			)
			self.resultEdit.SetMinSize((700, 180))

			self.historyList = sHelper.addLabeledControl(
				_("Lịch sử tính toán (&H - Bấm Enter vào mục lịch sử để dùng lại):"),
				wx.ListBox,
			)
			self.historyList.SetMinSize((700, 115))
			self.historyList.Bind(wx.EVT_LISTBOX_DCLICK, self.onHistoryRecall)
			self.historyList.Bind(wx.EVT_KEY_DOWN, self.onHistoryKeyDown)

			closeBtn = wx.Button(self, wx.ID_CANCEL, label=_("Đóng (Escape)"))
			closeBtn.Bind(wx.EVT_BUTTON, lambda e: self.Close())
			sHelper.addItem(closeBtn, flag=wx.ALIGN_RIGHT)

			mainSizer.Add(sHelper.sizer, 1, wx.EXPAND | wx.ALL, 12)
			self.SetSizer(mainSizer)
			self.Bind(wx.EVT_CHAR_HOOK, self.onCharHook)
			self.Bind(wx.EVT_CLOSE, self.onClose)

			self._refresh_history()
			if CasioMathEngine.last_visual and CasioMathEngine.last_visual != "Chưa có phép tính nào.":
				self.resultEdit.SetValue(CasioMathEngine.last_visual)

		def _refresh_history(self) -> None:
			self.historyList.Clear()
			for q, sp, _ in CasioMathEngine.history:
				self.historyList.Append(f"{q}  ==>  {sp}")

		def onModeChanged(self, evt) -> None:
			self.current_mode_idx = self.modeChoice.GetSelection()
			label, sample = _MODES[self.current_mode_idx]
			ui.message(_("Đã chọn {mode}. Ví dụ: {sample}").format(mode=label, sample=sample))

		def onInsertTemplate(self, evt=None) -> None:
			idx = self.modeChoice.GetSelection()
			if 0 <= idx < len(_MODES):
				sample = _MODES[idx][1]
				self.inputEdit.SetValue(sample)
				self.inputEdit.SetFocus()
				self.inputEdit.SelectAll()
				ui.message(_("Đã chèn mẫu: {sample}").format(sample=sample))

		def onCopyFullSolution(self, evt=None) -> None:
			if CasioMathEngine.last_visual and CasioMathEngine.last_visual != "Chưa có phép tính nào.":
				_copy_to_clipboard(CasioMathEngine.last_visual)
				ui.message(_("Đã sao chép toàn bộ lời giải chi tiết vào Clipboard."))
			else:
				ui.message(_("Chưa có lời giải nào để sao chép."))

		def onClearInput(self, evt=None) -> None:
			self.inputEdit.SetValue("")
			self.inputEdit.SetFocus()
			ui.message(_("Đã xóa ô nhập."))

		def onToggleSD(self, evt=None) -> None:
			CasioMathEngine.prefer_fraction = not CasioMathEngine.prefer_fraction
			mode_name = _("Ưu tiên Phân số tối giản (S<=>D)") if CasioMathEngine.prefer_fraction else _("Ưu tiên Số thập phân (S<=>D)")
			if self.inputEdit.GetValue().strip():
				self.onCalculate(None)
			else:
				ui.message(mode_name)

		def onCalculate(self, evt) -> None:
			raw = self.inputEdit.GetValue().strip()
			spoken, visual, clip_val = CasioMathEngine.evaluate_query(raw)
			self.resultEdit.SetValue(visual)
			if clip_val:
				_copy_to_clipboard(clip_val)
			self._refresh_history()
			try:
				tones.beep(880, 35)
			except Exception:
				pass
			ui.message(spoken)
			self.inputEdit.SelectAll()

		def onHistoryRecall(self, evt) -> None:
			sel = self.historyList.GetSelection()
			if 0 <= sel < len(CasioMathEngine.history):
				q, sp, vis = CasioMathEngine.history[sel]
				self.inputEdit.SetValue(q)
				self.resultEdit.SetValue(vis)
				self.inputEdit.SetFocus()
				self.inputEdit.SelectAll()
				ui.message(f"{q}: {sp}")

		def onHistoryKeyDown(self, evt) -> None:
			if evt.GetKeyCode() in (wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER):
				self.onHistoryRecall(evt)
			else:
				evt.Skip()

		def onCharHook(self, evt) -> None:
			code = evt.GetKeyCode()
			if code == wx.WXK_ESCAPE:
				self.Close()
				return
			if code == wx.WXK_F2:
				self.onToggleSD()
				return
			if code == wx.WXK_F3:
				nxt = (self.modeChoice.GetSelection() + 1) % len(_MODES)
				self.modeChoice.SetSelection(nxt)
				self.onModeChanged(None)
				return
			if code == wx.WXK_F4:
				self.onInsertTemplate()
				return
			if code == wx.WXK_F5:
				self.onCopyFullSolution()
				return
			if code == wx.WXK_F6:
				ui.message(CasioMathEngine.last_visual)
				return
			evt.Skip()

		def onClose(self, evt) -> None:
			CasioCalculatorDialog._instance = None
			self.Destroy()


def _extract_selected_or_clipboard_math() -> str:
	try:
		focus = api.getFocusObject()
		if focus is not None:
			tree = getattr(focus, "treeInterceptor", None)
			target = tree if (tree is not None and getattr(tree, "isReady", False)) else focus
			info = target.makeTextInfo(textInfos.POSITION_SELECTION)
			if info and not info.isCollapsed and info.text.strip():
				return info.text.strip()
	except Exception:
		pass
	try:
		clip = api.getClipData()
		if clip and str(clip).strip():
			return str(clip).strip()
	except Exception:
		pass
	return ""


if globalPluginHandler is not None:

	class GlobalPlugin(globalPluginHandler.GlobalPlugin):
		scriptCategory = _("Casio FX-NVDA v3.2.5 Pro (Máy Tính Khoa Học, Kinh Tế Vi Mô/Vĩ Mô & Xác Suất Thống Kê)")

		@script(
			description=_("Mở hộp thoại Máy Tính Cầm Tay Khoa Học & Toán Kinh Tế Casio FX-NVDA v3.2.5 Pro"),
			gesture="kb:NVDA+alt+c",
		)
		def script_openCasioCalculator(self, gesture) -> None:
			_suppress_alt_menu_activation()
			if wx is not None:
				wx.CallAfter(CasioCalculatorDialog.show_calculator)

		@script(
			description=_("Tính nhanh biểu thức/ma trận/cung cầu/doanh nghiệp/vĩ mô/thống kê đang bôi đen hoặc trong Clipboard (Nhấn đúp để điền kết quả vào vị trí con trỏ)"),
			gesture="kb:NVDA+alt+x",
		)
		def script_quickInlineSolve(self, gesture) -> None:
			_suppress_alt_menu_activation()
			repeat = getLastScriptRepeatCount()
			if repeat >= 1 and CasioMathEngine.last_clipboard_value:
				_copy_to_clipboard(CasioMathEngine.last_clipboard_value)
				_send_ctrl_v()
				ui.message(_("Đã điền kết quả: {val}").format(val=CasioMathEngine.last_clipboard_value))
				return

			expr = _extract_selected_or_clipboard_math()
			if not expr:
				ui.message(_("Hãy bôi đen hoặc copy biểu thức toán học rồi nhấn NVDA + Alt + X, hoặc nhấn NVDA + Alt + C để mở máy tính."))
				return

			spoken, _, clip_val = CasioMathEngine.evaluate_query(expr)
			if clip_val:
				_copy_to_clipboard(clip_val)
			ui.message(spoken)

		@script(
			description=_("Đọc lại kết quả tính toán gần nhất (Nhấn đúp để nghe lời giải chi tiết từng dòng)"),
			gesture="kb:NVDA+alt+r",
		)
		def script_readLastMathResult(self, gesture) -> None:
			_suppress_alt_menu_activation()
			repeat = getLastScriptRepeatCount()
			if repeat >= 1:
				ui.message(CasioMathEngine.last_visual)
			else:
				ui.message(CasioMathEngine.last_spoken)
