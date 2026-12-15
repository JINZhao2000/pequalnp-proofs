import Mathlib

private theorem baseStep (k : ℕ) (hk : 0 < k) :
    (3:ℤ)^(k+1) ∣ (2:ℤ)^(2*3^(k-1)) - 1 - 3^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    obtain ⟨q,hq⟩ := ih
    rw [pow_succ] at hq
    have h : (2:ℤ)^(2*3^(k-1)) = 1 + 3^k*(1+3*q) := by linarith
    have he : 2*3^(k+1-1) = 2*3^(k-1)*3 := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk, Nat.add_sub_cancel]
    rw [he, pow_mul, h, pow_succ, pow_succ]
    refine ⟨q + 3^(k-1)*(1+3*q)^2 + (3^(k-1))^2*(1+3*q)^3, ?_⟩
    rw [show (3:ℤ)^k = 3^(k-1)*3 by rw [← pow_succ, Nat.sub_add_cancel hk]]
    ring

private theorem step (k j t : ℕ) (hk : 0 < k) :
    (3:ℤ)^(k+1) ∣ (2:ℤ)^(j+(2*3^(k-1))*t) - 2^j - (3:ℤ)^k * ((-1:ℤ)^j * (t:ℤ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let b := j + 2*3^(k-1)*t
    have hp : (3:ℤ) ∣ 2^b - (-1)^j := by
      have hm : (2:ℤ) ≡ -1 [ZMOD 3] := by decide
      have h := hm.pow b
      rw [show (-1:ℤ)^b = (-1)^j by
        unfold b
        rw [pow_add, mul_assoc, pow_mul, show (-1:ℤ)^2 = 1 by norm_num, one_pow, mul_one]] at h
      exact Int.modEq_iff_dvd.mp h.symm
    obtain ⟨q,hq⟩ := baseStep k hk
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := ih
    refine ⟨s + 2^b*q + r, ?_⟩
    rw [Nat.mul_succ, ← add_assoc, pow_add, Nat.cast_succ]
    unfold b at *
    rw [pow_succ] at hq hs ⊢
    linear_combination hs + (2:ℤ)^(j+2*3^(k-1)*t)*hq + (3:ℤ)^k*hr

private theorem period (k i j : ℕ) (hk : 0 < k) (hij : j ≤ i)
    (hd : (3:ℤ)^k ∣ (2:ℤ)^i - 2^j) : 2*3^(k-1) ∣ i-j := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hm : (2:ℤ) ≡ -1 [ZMOD 3] := by decide
    rw [pow_one] at hd
    have h := (hm.pow j).symm.trans ((Int.modEq_iff_dvd.mpr hd).trans (hm.pow i))
    rw [show i = j + (i-j) by omega, pow_add] at h
    rcases Nat.even_or_odd (i-j) with he|ho
    · simpa using even_iff_two_dvd.mp he
    · rw [ho.neg_one_pow] at h
      rcases Nat.even_or_odd j with hj|hj
      · rw [hj.neg_one_pow] at h
        exact absurd h (by decide)
      · rw [hj.neg_one_pow] at h
        exact absurd h (by decide)
  | succ k hk ih =>
    obtain ⟨t,ht⟩ := ih (dvd_trans (pow_dvd_pow _ (by omega : k ≤ k+1)) hd)
    have h := step k j t hk
    rw [← ht, Nat.add_sub_of_le hij] at h
    have d := dvd_sub hd h
    rw [sub_sub_cancel, pow_succ] at d
    have d' := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^k ≠ 0)).mp d
    have dt : (3:ℤ) ∣ (t:ℤ) := by
      simpa [← mul_assoc, ← mul_pow] using dvd_mul_of_dvd_right d' ((-1:ℤ)^j)
    have dn : 3 ∣ t := by exact_mod_cast dt
    rw [ht, Nat.add_sub_cancel, show 3^k = 3^(k-1)*3 by rw [← pow_succ, Nat.sub_add_cancel hk], ← mul_assoc]
    exact mul_dvd_mul_left _ dn

theorem OG.S020be540abc00f09555666eb4d7238ef :
  ∀ (k e j : ℕ) (u : ℤ), 0 < k →
    (2:ℤ)^e = 2^j + 3^k*u → ¬ (3:ℤ) ∣ u →
    ∃ z : ℤ, (e:ℤ) - j = 2*3^(k-1)*z ∧ (3:ℤ) ∣ u - (-1)^j*z ∧ ¬ (3:ℤ) ∣ z := by
  intro k e j u hk he hu
  have forward (a b : ℕ) (v : ℤ) (hab : b ≤ a)
      (h : (2:ℤ)^a - 2^b = 3^k*v) :
      ∃ t : ℕ, a = b + 2*3^(k-1)*t ∧ (3:ℤ) ∣ v - (-1)^b*(t:ℤ) := by
    obtain ⟨t, ht⟩ := period k a b hk hab ⟨v,h⟩
    have eq : a = b + 2*3^(k-1)*t := by omega
    refine ⟨t,eq,?_⟩
    have hs := step k b t hk
    rw [← eq, h, ← mul_sub, pow_succ] at hs
    exact (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^k ≠ 0)).mp hs
  suffices ∃ z : ℤ, (e:ℤ) - j = 2*3^(k-1)*z ∧ (3:ℤ) ∣ u - (-1)^j*z by
    obtain ⟨z,hz,hd⟩ := this
    exact ⟨z,hz,hd,fun h => hu (by simpa using dvd_add hd (dvd_mul_of_dvd_right h ((-1:ℤ)^j)))⟩
  rcases le_total j e with h|h
  · obtain ⟨t,ht,hd⟩ := forward e j u h (by linarith)
    refine ⟨t,?_,hd⟩
    rw [ht]
    push_cast
    ring
  · obtain ⟨t,ht,hd⟩ := forward j e (-u) h (by linarith)
    refine ⟨-(t:ℤ),?_,?_⟩
    · rw [ht]
      push_cast
      ring
    · rw [ht, pow_add, mul_assoc 2, pow_mul, show (-1:ℤ)^2 = 1 by norm_num, one_pow, mul_one]
      convert dvd_neg.mpr hd using 1
      ring
