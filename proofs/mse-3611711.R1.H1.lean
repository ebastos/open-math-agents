import OMAReductions.R_mse_3611711_R1

-- Step mse-3611711.R1.H1
-- Credit: @ebastos

open Metric
open OMA.S_mse_3611711 (mesh)

namespace OMA.P_mse_3611711_R1_H1

private noncomputable def trunc (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x⌋ else ⌈x⌉

private lemma trunc_abs_le (x : ℝ) : |(trunc x : ℝ)| ≤ |x| := by
  unfold trunc
  split_ifs with hx
  · have h0 : (0 : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hx
    have hle : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    rw [abs_of_nonneg h0, abs_of_nonneg hx]
    exact hle
  · have hx' : x < 0 := lt_of_not_ge hx
    have h0 : (⌈x⌉ : ℝ) ≤ 0 := by
      have : ⌈x⌉ ≤ 0 := Int.ceil_le.mpr (by exact_mod_cast hx'.le)
      exact_mod_cast this
    have hle : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
    rw [abs_of_nonpos h0, abs_of_neg hx']
    linarith

private lemma trunc_sub_abs_le_one (x : ℝ) : |x - (trunc x : ℝ)| ≤ 1 := by
  unfold trunc
  split_ifs with hx
  · have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have h2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    rw [abs_le]
    constructor <;> linarith
  · have h1 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
    have h2 : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
    rw [abs_le]
    constructor <;> linarith

private lemma complex_sq_norm (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem h1_proof : OMA.R_mse_3611711_R1.H1 := by
  intro k hk z hz
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  let a : ℤ := trunc ((k : ℝ) * z.re)
  let b : ℤ := trunc ((k : ℝ) * z.im)
  let u : ℂ := ((a : ℂ) + (b : ℂ) * Complex.I) / (k : ℂ)
  have ha_abs : |(a : ℝ)| ≤ (k : ℝ) * |z.re| := by
    have h1 := trunc_abs_le ((k : ℝ) * z.re)
    rwa [abs_mul, abs_of_pos hkR] at h1
  have hb_abs : |(b : ℝ)| ≤ (k : ℝ) * |z.im| := by
    have h1 := trunc_abs_le ((k : ℝ) * z.im)
    rwa [abs_mul, abs_of_pos hkR] at h1
  have ha_mem : a ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
    rw [Finset.mem_Icc]
    have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
    have hle : |(a : ℝ)| ≤ (k : ℝ) := ha_abs.trans (by nlinarith)
    have hab := abs_le.mp hle
    exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
  have hb_mem : b ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
    rw [Finset.mem_Icc]
    have him : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
    have hle : |(b : ℝ)| ≤ (k : ℝ) := hb_abs.trans (by nlinarith)
    have hab := abs_le.mp hle
    exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
  have hu_eq : u = ((((a : ℝ) / (k : ℝ)) : ℝ) : ℂ) + ((((b : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
    dsimp [u]
    push_cast
    ring
  have hu_re : u.re = (a : ℝ) / (k : ℝ) := by
    rw [hu_eq]
    simp
  have hu_im : u.im = (b : ℝ) / (k : ℝ) := by
    rw [hu_eq]
    simp
  have hu_norm : ‖u‖ ≤ 1 := by
    have hsq : ‖u‖ ^ 2 ≤ 1 ^ 2 := by
      rw [complex_sq_norm, hu_re, hu_im]
      have ha2 : (a : ℝ) ^ 2 ≤ ((k : ℝ) * z.re) ^ 2 := by
        have h1 : |(a : ℝ)| ^ 2 ≤ ((k : ℝ) * |z.re|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) ha_abs 2
        simpa [sq_abs, mul_pow] using h1
      have hb2 : (b : ℝ) ^ 2 ≤ ((k : ℝ) * z.im) ^ 2 := by
        have h1 : |(b : ℝ)| ^ 2 ≤ ((k : ℝ) * |z.im|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
        simpa [sq_abs, mul_pow] using h1
      have hz2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have h1 : ‖z‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
        rw [complex_sq_norm] at h1
        linarith
      have hnum : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
        calc (a : ℝ) ^ 2 + (b : ℝ) ^ 2
            ≤ ((k : ℝ) * z.re) ^ 2 + ((k : ℝ) * z.im) ^ 2 := add_le_add ha2 hb2
          _ = (k : ℝ) ^ 2 * (z.re ^ 2 + z.im ^ 2) := by ring
          _ ≤ (k : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg _)
          _ = (k : ℝ) ^ 2 := mul_one _
      rw [div_pow, div_pow, ← add_div, div_le_iff₀ (pow_pos hkR 2)]
      linarith
    nlinarith [norm_nonneg u]
  have hu_mesh : u ∈ mesh k := by
    unfold mesh
    rw [Finset.mem_filter]
    refine ⟨?_, hu_norm⟩
    rw [Finset.mem_image]
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩, rfl⟩
  refine ⟨u, hu_mesh, ?_⟩
  rw [dist_eq_norm]
  have hd_re : |(z - u).re| ≤ 1 / (k : ℝ) := by
    rw [Complex.sub_re, hu_re]
    have heq : z.re - (a : ℝ) / (k : ℝ) = ((k : ℝ) * z.re - (a : ℝ)) / (k : ℝ) := by
      field_simp [hkR.ne']
    rw [heq, abs_div, abs_of_pos hkR]
    exact div_le_div_of_nonneg_right (trunc_sub_abs_le_one ((k : ℝ) * z.re)) hkR.le
  have hd_im : |(z - u).im| ≤ 1 / (k : ℝ) := by
    rw [Complex.sub_im, hu_im]
    have heq : z.im - (b : ℝ) / (k : ℝ) = ((k : ℝ) * z.im - (b : ℝ)) / (k : ℝ) := by
      field_simp [hkR.ne']
    rw [heq, abs_div, abs_of_pos hkR]
    exact div_le_div_of_nonneg_right (trunc_sub_abs_le_one ((k : ℝ) * z.im)) hkR.le
  have hsq : ‖z - u‖ ^ 2 ≤ (2 / (k : ℝ)) ^ 2 := by
    rw [complex_sq_norm]
    have hre2 : (z - u).re ^ 2 ≤ (1 / (k : ℝ)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd_re 2
    have him2 : (z - u).im ^ 2 ≤ (1 / (k : ℝ)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd_im 2
    have hpos : (0 : ℝ) ≤ (1 / (k : ℝ)) ^ 2 := sq_nonneg _
    have h4 : (2 / (k : ℝ)) ^ 2 = 4 * (1 / (k : ℝ)) ^ 2 := by ring
    linarith
  have h2k : (0 : ℝ) ≤ 2 / (k : ℝ) := by positivity
  nlinarith [norm_nonneg (z - u)]

end OMA.P_mse_3611711_R1_H1

theorem OMA.solution : OMA.R_mse_3611711_R1.H1 :=
  OMA.P_mse_3611711_R1_H1.h1_proof
