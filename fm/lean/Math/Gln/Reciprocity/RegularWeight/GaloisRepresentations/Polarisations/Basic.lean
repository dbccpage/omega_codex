import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.PairingMultiplier
section
open scoped Matrix Kronecker
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace SchurPolarization
variable {p n : ℕ} [Fact p.Prime]

theorem clause2 (hcm : FCm) {F : Fld} {ρ : Rep p n} (hN : Nice F) (hn : 0 < n) (hi : Irr F ρ)
    (hodd : Odd n) (hPA : PolAny F ρ) : Pol F ρ := by
  obtain ⟨χ0, h⟩ := hPA
  refine ⟨χ0, fun c hc => ?_⟩
  obtain ⟨hχ, X, hX⟩ := h c hc
  exact sym_of_odd hn hi (cc_sq hcm hc) (cc_conj hcm hN hc) hodd hX hχ

theorem chi_conj {F : Fld} {χ : AbsGaloisRat → Ql p} (hχm : ∀ a ∈ Gal F, ∀ b ∈ Gal F, χ (a * b) = χ a * χ b)
    (hχ1 : χ 1 = 1) {s g : AbsGaloisRat} (hs : s ∈ Gal F) (hg : g ∈ Gal F) : χ (s⁻¹ * g * s) = χ g := by
  have hsi := (Gal F).inv_mem hs
  rw [hχm _ ((Gal F).mul_mem hsi hg) _ hs, hχm _ hsi _ hg, mul_comm (χ s⁻¹), mul_assoc, ← hχm _ hsi _ hs,
    inv_mul_cancel, hχ1, mul_one]

theorem twice {T χ : AbsGaloisRat → Ql p} {K F : Fld} {y c : AbsGaloisRat} (hc : c * c = 1)
    (hKF : Gal K ≤ Gal F) (hy : y ∈ Gal F)
    (hnorm : ∀ s ∈ Gal F, ∀ g ∈ Gal K, s⁻¹ * g * s ∈ Gal K)
    (hcK : ∀ g ∈ Gal K, c⁻¹ * g * c ∈ Gal K)
    (hk : c⁻¹ * y * c * y⁻¹ ∈ Gal K)
    (hT : ∀ k ∈ Gal K, ∀ h ∈ Gal K, T (k⁻¹ * h * k) = T h)
    (hχc : ∀ g ∈ Gal K, χ (c⁻¹ * g * c) = χ g)
    (hχm : ∀ a ∈ Gal F, ∀ b ∈ Gal F, χ (a * b) = χ a * χ b) (hχ1 : χ 1 = 1)
    (hR : ∀ g ∈ Gal K, T (y⁻¹ * g * y) = χ g * T (c⁻¹ * g⁻¹ * c)) :
    ∀ h ∈ Gal K, T ((y * y)⁻¹ * h * (y * y)) = T h := by
  intro h hh
  set k := c⁻¹ * y * c * y⁻¹
  set w := c⁻¹ * h⁻¹ * c
  have hw : w ∈ Gal K := hcK _ ((Gal K).inv_mem hh)
  have hg1 : y⁻¹ * h * y ∈ Gal K := hnorm y hy h hh
  have hg2 : k⁻¹ * w * k ∈ Gal K := hnorm k (hKF hk) w hw
  have e1 : (y * y)⁻¹ * h * (y * y) = y⁻¹ * (y⁻¹ * h * y) * y := by group
  have e2 : c⁻¹ * (y⁻¹ * h * y)⁻¹ * c = y⁻¹ * (k⁻¹ * w * k) * y := by simp only [k, w]; group
  have e3 : c⁻¹ * (k⁻¹ * w * k)⁻¹ * c = (c⁻¹ * k * c)⁻¹ * ((c * c)⁻¹ * h * (c * c)) * (c⁻¹ * k * c) := by
    simp only [w]; group
  rw [hc, inv_one, one_mul, mul_one] at e3
  rw [e1, hR _ hg1, e2, hR _ hg2, e3, hT _ (hcK k hk) h hh, chi_conj hχm hχ1 hy (hKF hh),
    chi_conj hχm hχ1 (hKF hk) (hKF hw), hχc _ ((Gal K).inv_mem hh), ← mul_assoc,
    ← hχm _ (hKF hh) _ (hKF ((Gal K).inv_mem hh)), mul_inv_cancel, hχ1, one_mul]



theorem odd_idx {F K : Fld} {d : ℕ} {x : Fin d → AbsGaloisRat} (hx : Reps F K x) (hd : Odd d)
    (hnorm : ∀ s ∈ Gal F, ∀ g ∈ Gal K, s⁻¹ * g * s ∈ Gal K) {y : AbsGaloisRat} (hy : y ∈ Gal F) (hy2 : y * y ∈ Gal K) :
    y ∈ Gal K := by
  classical
  set N := (Gal K).subgroupOf (Gal F)
  have hN : N.Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    have := hnorm (g⁻¹ : Gal F) (g⁻¹).2 a ha
    simpa using this⟩
  let f : Fin d → ↥(Gal F) ⧸ N := fun i => QuotientGroup.mk ⟨x i, hx.1 i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i i' h
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h
      obtain ⟨j, -, hj⟩ := hx.2 (x i') (hx.1 i')
      have h1 := hj i h
      have h2 := hj i' (by show (x i')⁻¹ * x i' ∈ Gal K; rw [inv_mul_cancel]; exact (Gal K).one_mem)
      rw [h1, h2]
    · intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨i, hi, -⟩ := hx.2 g g.2
      refine ⟨i, ?_⟩
      simp only [f]
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simpa using hi
  have hcard : Nat.card (↥(Gal F) ⧸ N) = d := by
    rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hpow : y ^ d ∈ Gal K := by
    have h1 := pow_card_eq_one' (G := ↥(Gal F) ⧸ N) (x := QuotientGroup.mk ⟨y, hy⟩)
    rw [hcard, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
    simpa using h1
  obtain ⟨e, he⟩ := hd
  have h3 : y ^ d = (y * y) ^ e * y := by rw [he, pow_succ, pow_mul, sq]
  have h4 : y = ((y * y) ^ e)⁻¹ * y ^ d := by rw [h3]; group
  rw [h4]
  exact (Gal K).mul_mem ((Gal K).inv_mem ((Gal K).pow_mem hy2 e)) hpow

theorem tr_conj {K : Fld} {m : ℕ} {σ : Rep p m} (hσ : IsRep K σ) {k h : AbsGaloisRat} (hk : k ∈ Gal K) (hh : h ∈ Gal K) :
    trc σ (k⁻¹ * h * k) = trc σ h := by
  have hki := (Gal K).inv_mem hk
  simp only [trc]
  rw [hσ.1 _ ((Gal K).mul_mem hki hh) _ hk, hσ.1 _ hki _ hh, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle,
    ← Units.val_mul, ← hσ.1 _ hk _ hki, mul_inv_cancel, rho_one hσ, Units.val_one, Matrix.one_mul]

theorem tr_rel {F : Fld} {ρ : Rep p n} {c : AbsGaloisRat} {χ : AbsGaloisRat → Ql p} {X : GL (Fin n) (Ql p)}
    (hρ : IsRep F ρ) (hc : c * c = 1) (hcF : ∀ g ∈ Gal F, c * g * c ∈ Gal F) (hE : PEq F ρ c χ X.val)
    {g : AbsGaloisRat} (hg : g ∈ Gal F) : trc ρ g = χ g * trc ρ (c⁻¹ * g⁻¹ * c) := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hB : ρ (c⁻¹ * g⁻¹ * c) = (ρ (c * g * c))⁻¹ := by
    rw [hci, eq_inv_iff_mul_eq_one, ← hρ.1 _ (hcF _ ((Gal F).inv_mem hg)) _ (hcF g hg),
      show c * g⁻¹ * c * (c * g * c) = c * g⁻¹ * (c * c) * g * c by simp only [mul_assoc], hc, mul_one,
      show c * g⁻¹ * g * c = c * c by group, hc, rho_one hρ]
  have hX : X.val * (X⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hBB : (ρ (c * g * c)).val * ((ρ (c * g * c))⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1 : (ρ g).valᵀ = χ g • (X.val * ((ρ (c * g * c))⁻¹).val * (X⁻¹).val) := by
    calc (ρ g).valᵀ = (ρ g).valᵀ * X.val * ((ρ (c * g * c)).val * ((ρ (c * g * c))⁻¹).val) * (X⁻¹).val := by
          rw [hBB, Matrix.mul_one, Matrix.mul_assoc, hX, Matrix.mul_one]
      _ = ((ρ g).valᵀ * X.val * (ρ (c * g * c)).val) * ((ρ (c * g * c))⁻¹).val * (X⁻¹).val := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE g hg, Matrix.smul_mul, Matrix.smul_mul]
  simp only [trc]
  rw [← Matrix.trace_transpose, h1, Matrix.trace_smul, smul_eq_mul, hB, Matrix.trace_mul_cycle,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]



theorem scal_val {m : ℕ} (u : (Ql p)ˣ) : (Matrix.GeneralLinearGroup.scalar (Fin m) u).val = (u : Ql p) • (1 : Matrix (Fin m) (Fin m) (Ql p)) := by
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply]

theorem polarisationEq_of_iso {K : Fld} {m : ℕ} {σ τ0 : Rep p m} {c : AbsGaloisRat} {χ : AbsGaloisRat → (Ql p)ˣ} (hc : c * c = 1)
    (hd : IsDual (Gal K) (conjugateRep c σ) τ0) {Y : GL (Fin m) (Ql p)}
    (hY : ∀ g ∈ Gal K, twRep χ τ0 g = Y * σ g * Y⁻¹) : PEq K σ c (fun g => (χ g : Ql p)) Y.valᵀ := by
  intro g hg
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have h1 := congrArg Units.val (hY g hg)
  simp only [twRep, Units.val_mul, scal_val, Matrix.smul_mul, Matrix.one_mul] at h1
  rw [hd g hg] at h1
  simp only [conjugateRep, hci] at h1
  set B := σ (c * g * c)
  have h2 := congrArg Matrix.transpose h1
  rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul] at h2
  have hYY : Y.valᵀ * (Y⁻¹).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]
  have hBB : (B⁻¹).val * B.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  show (σ g).valᵀ * Y.valᵀ * B.val = (χ g : Ql p) • Y.valᵀ
  calc (σ g).valᵀ * Y.valᵀ * B.val = Y.valᵀ * ((Y⁻¹).valᵀ * ((σ g).valᵀ * Y.valᵀ)) * B.val := by
        rw [← Matrix.mul_assoc Y.valᵀ, hYY, Matrix.one_mul]
    _ = Y.valᵀ * ((χ g : Ql p) • (B⁻¹).val) * B.val := by rw [h2]
    _ = (χ g : Ql p) • Y.valᵀ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hBB, Matrix.mul_one]

theorem eps_one (hab : FAb) : eps p 1 = 1 := by
  have h := ((hab.2 p).2.2.2.1 1 1)
  rw [mul_one] at h
  exact (mul_eq_left₀ (h.2)).mp h.1.symm

theorem eps_comm (hab : FAb) (a b : AbsGaloisRat) : eps p (a⁻¹ * b * a * b⁻¹) = 1 := by
  have hm := fun a b => ((hab.2 p).2.2.2.1 a b).1
  have h1 : eps p a⁻¹ * eps p a = 1 := by rw [← hm, inv_mul_cancel, eps_one hab]
  have h2 : eps p b * eps p b⁻¹ = 1 := by rw [← hm, mul_inv_cancel, eps_one hab]
  rw [hm, hm, hm]
  calc eps p a⁻¹ * eps p b * eps p a * eps p b⁻¹ = (eps p a⁻¹ * eps p a) * (eps p b * eps p b⁻¹) := by ring
    _ = 1 := by rw [h1, h2, one_mul]

end SchurPolarization
end RegularReciprocity
end
end
section
open scoped Matrix Kronecker
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace SchurPolarization
variable {p n : ℕ} [Fact p.Prime]

theorem clause3 (hcm : FCm) (hgal : GaloisCorrespondenceLaws) (hab : FAb) (hbn : ABn) (hops : RepresentationOperations) (hind : RepresentationInduction) (hjh : AJh)
    {F : Fld} {ρ : Rep p n} (hN : Nice F) (hn : 0 < n) (hρ : IsRep F ρ) (hi : Irr F ρ) (hodd : Odd n)
    (hPA : PolAny F ρ) : ∀ (K : Fld) (m d : ℕ) (x : Fin d → AbsGaloisRat) (σ : Rep p m), Nice K → F ≤ K →
    (∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal K) → IsRep K σ → IsInd F K x σ ρ → Odd m ∧ PolAny K σ := by
  classical
  intro K m d x σ hK hFK heps hσ hI
  have hKd := fin_of_nice hK
  have hKF : Gal K ≤ Gal F := (hgal.1 F K).1.mpr hFK
  obtain ⟨hnd, htr, -, -, hirr, hdist, -⟩ := (hind p m F K (Fin d) x σ hKd hFK hσ).2 n ρ hρ hI
  rw [Fintype.card_fin] at hnd
  have hod : Odd (d * m) := hnd ▸ hodd
  have hmodd : Odd m := (Nat.odd_mul.mp hod).2
  have hdodd : Odd d := (Nat.odd_mul.mp hod).1
  have hm : 0 < m := hmodd.pos
  refine ⟨hmodd, ?_⟩
  have hx := hI.1
  have hσi : Irr K σ := hirr hi
  have hnorm : ∀ s ∈ Gal F, ∀ g ∈ Gal K, s⁻¹ * g * s ∈ Gal K := by
    intro s hs g hg
    have e : s⁻¹ * g * s = (s⁻¹ * g * s * g⁻¹) * g := by group
    rw [e]
    refine (Gal K).mul_mem (heps _ ?_ (eps_comm hab s g)) hg
    exact (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hs) (hKF hg)) hs)
      ((Gal F).inv_mem (hKF hg))
  have hmv : ∀ s ∈ Gal F, Moves s K K := fun s hs g => ⟨fun h => hnorm s hs g h, fun h => by
    have := hnorm s⁻¹ ((Gal F).inv_mem hs) _ h
    simpa [mul_assoc] using this⟩
  have hstab : Stable (Gal F) K := ((hgal.1 F K).2.2.2 hKd hFK).2.2.1.mpr hmv
  have hdis := (hdist hm hstab hσi).mp hi
  obtain ⟨χ0, hP⟩ := hPA
  refine ⟨χ0, fun c hc => ⟨fun g hg => (hP c hc).1 g (hKF hg), ?_⟩⟩
  obtain ⟨hχc, X, hX⟩ := hP c hc
  have hcc := cc_sq hcm hc
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have hcF := cc_conj hcm hN hc
  have hcK := cc_conj hcm hK hc
  have hmvc : Moves c K K := (((hcm.2.2.2.2 K hKd).2.2.2 hK).2 c hc).1
  have hχm : ∀ a ∈ Gal F, ∀ b ∈ Gal F, χ0 (a * b) = χ0 a * χ0 b := fun a ha b hb =>
    chi_mul hn hρ hcc hcF hX ha hb
  have hχ1 : χ0 1 = 1 := chi_one hn hρ hcc hcF hX
  have hne : ∀ g ∈ Gal F, χ0 g ≠ 0 := fun g hg => chi_ne hn hX hg
  set χu : AbsGaloisRat → (Ql p)ˣ := fun g => if h : χ0 g = 0 then 1 else Units.mk0 (χ0 g) h with hχu
  have hu : ∀ g ∈ Gal F, (χu g : Ql p) = χ0 g := fun g hg => by
    simp only [χu, dif_neg (hne g hg), Units.val_mk0]
  have hχrep : IsRep K (chRep χu) := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [chRep]
      rw [← map_mul]
      congr 1
      apply Units.ext
      rw [Units.val_mul, hu _ (hKF ((Gal K).mul_mem ha hb)), hu a (hKF ha), hu b (hKF hb), hχm a (hKF ha) b (hKF hb)]
    · have hcont := (chi_cont hn hρ hcF hX).mono hKF
      refine (hcont.smul continuousOn_const (g := fun _ => (1 : Matrix (Fin 1) (Fin 1) (Ql p)))).congr fun g hg => ?_
      simp only [chRep]
      show _ = χ0 g • (1 : Matrix (Fin 1) (Fin 1) (Ql p))
      rw [scal_val, hu g (hKF hg)]
  have hO := fun {m' : ℕ} (r : Rep p m') (hr : IsRep K r) => hops p m' K r hKd hr
  have hr : ∀ j, IsRep K (conjugateRep (x j) σ) ∧ Irr K (conjugateRep (x j) σ) := fun j =>
    ⟨((hO σ hσ).2.2.2.1 (x j) K (hmv _ (hx.1 j))).1, ((hO σ hσ).2.2.2.1 (x j) K (hmv _ (hx.1 j))).2.1 hσi⟩
  have hq : ∀ j, IsRep K (conjugateRep c (conjugateRep (x j) σ)) ∧ Irr K (conjugateRep c (conjugateRep (x j) σ)) := fun j =>
    ⟨((hO _ (hr j).1).2.2.2.1 c K hmvc).1, ((hO _ (hr j).1).2.2.2.1 c K hmvc).2.1 (hr j).2⟩
  choose τ hτ using fun j => ((hO _ (hq j).1).2.1.1)
  have hτf := fun j => (hO _ (hq j).1).2.1.2 (τ j) (hτ j)
  have hsf := fun j => (hO _ (hτf j).1).2.2.1 χu hχrep
  have hcK' : ∀ g ∈ Gal K, c⁻¹ * g⁻¹ * c ∈ Gal K := fun g hg => by rw [hci]; exact hcK _ ((Gal K).inv_mem hg)
  have htrK : ∀ g ∈ Gal K, trc ρ g = ∑ j, trc (conjugateRep (x j) σ) g := fun g hg => by
    rw [htr g (hKF hg)]
    exact Finset.sum_congr rfl fun j _ => by rw [if_pos (hnorm _ (hx.1 j) g hg)]; rfl
  have hsum : ∀ g ∈ Gal K, ∑ j, trc (conjugateRep (x j) σ) g = ∑ j, trc (twRep χu (τ j)) g := by
    intro g hg
    rw [← htrK g hg]
    have e : ∀ j, trc (twRep χu (τ j)) g = χ0 g * trc (conjugateRep (x j) σ) (c⁻¹ * g⁻¹ * c) := fun j => by
      rw [(hsf j).2.2.1 g, (hτf j).2.1 g hg, hu g (hKF hg)]; rfl
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← htrK _ (hcK' g hg)]
    exact tr_rel hρ hcc hcF hX (hKF hg)
  have hAJ := hjh p K (Fin d) (Fin d) (fun _ => m) (fun _ => m) (fun j => conjugateRep (x j) σ)
    (fun j => twRep χu (τ j)) hKd (fun j => ⟨hm, (hr j).1⟩)
    (fun j => ⟨hm, (hsf j).1, (hsf j).2.2.2.1 ((hτf j).2.2.1 (hq j).2)⟩) hsum
  obtain ⟨j0, hj0, -⟩ := hx.2 1 (Gal F).one_mem
  have hx0 : x j0 ∈ Gal K := by simpa using (Gal K).inv_mem hj0
  obtain ⟨i, -, hi1⟩ := hAJ.2 le_rfl j0
  set y := x i with hy
  have hR : ∀ g ∈ Gal K, trc σ (y⁻¹ * g * y) = χ0 g * trc σ (c⁻¹ * g⁻¹ * c) := fun g hg => by
    have := hi1 g hg
    rw [(hsf j0).2.2.1 g, (hτf j0).2.1 g hg, hu g (hKF hg)] at this
    rw [← tr_conj hσ hx0 (hcK' g hg)]
    exact this
  have hyF : y ∈ Gal F := hx.1 i
  have hk : c⁻¹ * y * c * y⁻¹ ∈ Gal K := by
    refine heps _ ?_ (eps_comm hab c y)
    have : c⁻¹ * y * c ∈ Gal F := by rw [hci]; exact hcF y hyF
    exact (Gal F).mul_mem this ((Gal F).inv_mem hyF)
  have hχcK : ∀ g ∈ Gal K, χ0 (c⁻¹ * g * c) = χ0 g := fun g hg => by rw [hci]; exact hχc g (hKF hg)
  have hcK2 : ∀ g ∈ Gal K, c⁻¹ * g * c ∈ Gal K := fun g hg => by rw [hci]; exact hcK g hg
  have htw := twice hcc hKF hyF hnorm hcK2 hk (fun k hk h hh => tr_conj hσ hk hh) hχcK hχm hχ1 hR
  have hyy : y * y ∈ Gal K := by
    obtain ⟨j, hj, -⟩ := hx.2 (y * y) ((Gal F).mul_mem hyF hyF)
    have hjj : j = j0 := hdis j j0 fun g hg => by
      show trc σ ((x j)⁻¹ * g * x j) = trc σ ((x j0)⁻¹ * g * x j0)
      rw [tr_conj hσ hx0 hg]
      have e : (x j)⁻¹ * g * x j =
          ((x j)⁻¹ * (y * y))⁻¹⁻¹ * ((y * y)⁻¹ * g * (y * y)) * ((x j)⁻¹ * (y * y))⁻¹ := by group
      rw [e, tr_conj hσ ((Gal K).inv_mem hj) (hnorm _ ((Gal F).mul_mem hyF hyF) g hg), htw g hg]
    rw [hjj] at hj
    have e : y * y = x j0 * ((x j0)⁻¹ * (y * y)) := by group
    rw [e]
    exact (Gal K).mul_mem hx0 hj
  have hyK := odd_idx hx hdodd hnorm hyF hyy
  have htrs : ∀ g ∈ Gal K, trc σ g = χ0 g * trc σ (c⁻¹ * g⁻¹ * c) := fun g hg => by
    rw [← hR g hg, tr_conj hσ hyK hg]
  obtain ⟨τ0, hτ0⟩ := (hO _ ((hO σ hσ).2.2.2.1 c K hmvc).1).2.1.1
  have hτ0f := (hO _ ((hO σ hσ).2.2.2.1 c K hmvc).1).2.1.2 τ0 hτ0
  have hs0 := (hO _ hτ0f.1).2.2.1 χu hχrep
  obtain ⟨Y, hY⟩ := (hbn p m K σ hKd hσ).2.1 (twRep χu τ0) hs0.1 hσi fun g hg => by
    rw [hs0.2.2.1 g, hτ0f.2.1 g hg, hu g (hKF hg), htrs g hg]
    rfl
  have hPE := polarisationEq_of_iso hcc hτ0 hY
  refine ⟨⟨Y.valᵀ, (Y⁻¹).valᵀ, ?_, ?_⟩, fun g hg => ?_⟩
  · rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  · have h5 := hPE g hg
    simp only at h5
    rw [hu g (hKF hg)] at h5
    exact h5

end SchurPolarization
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St

theorem aPol (c : FCm) (g : GaloisCorrespondenceLaws) (a : FAb) (bn : ABn) (o : RepresentationOperations) (i : RepresentationInduction) (j : AJh) : PolarisationMultiplierLaw :=
  fun _ _ _ _ _ hN hn hρ hi =>
    ⟨fun hP => SchurPolarization.clause1 c hN hn hρ hi hP, fun hodd hPA => SchurPolarization.clause2 c hN hn hi hodd hPA,
      fun hodd hPA => SchurPolarization.clause3 c g a bn o i j hN hn hρ hi hodd hPA⟩

end RegularReciprocity

end
end
