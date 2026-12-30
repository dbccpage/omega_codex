import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace AutomorphicUninduction
theorem finiteDimensional_of_nice {k : Fld} (h : Nice k) : IsFiniteOverRat k := by
  obtain ⟨hn, -⟩ := h
  infer_instance

theorem rep_one {p n : ℕ} [Fact p.Prime] {K : Fld} {σ : Rep p n} (h : IsRep K σ) : σ 1 = 1 := by
  have h1 := h.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h1
  have := congrArg (fun u => (σ 1)⁻¹ * u) h1
  simpa using this.symm

theorem rep_inv {p n : ℕ} [Fact p.Prime] {K : Fld} {σ : Rep p n} (h : IsRep K σ) {a : AbsGaloisRat} (ha : a ∈ Gal K) :
    σ a⁻¹ = (σ a)⁻¹ := by
  have h1 := h.1 a⁻¹ (inv_mem ha) a ha
  rw [inv_mul_cancel, rep_one h] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

theorem trace_conjugateRep {p n : ℕ} [Fact p.Prime] {K : Fld} {σ : Rep p n} (h : IsRep K σ) {a g : AbsGaloisRat} (ha : a ∈ Gal K)
    (hg : g ∈ Gal K) : trc (conjugateRep a σ) g = trc σ g := by
  unfold trc conjugateRep
  rw [h.1 _ (mul_mem (inv_mem ha) hg) _ ha, h.1 _ (inv_mem ha) _ hg, rep_inv h ha]
  simp only [Units.val_mul]
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

variable {W : World}

def innerProductHom {k : Fld} (C : W.I k) : W.I k →+ ℕ where
  toFun A := World.ip A C
  map_zero' := by simp [World.ip]
  map_add' A B := by simp [World.ip, Multiset.map_add, Multiset.sum_add]

theorem innerProduct_finset_sum_left {k : Fld} {J : Type} [Fintype J] (D : J → W.I k) (C : W.I k) :
    World.ip (∑ i, D i) C = ∑ i, World.ip (D i) C :=
  map_sum (innerProductHom C) D Finset.univ

theorem innerProduct_singleton_singleton {k : Fld} (t s : W.C k) : World.ip ({t} : W.I k) {s} = if t = s then 1 else 0 := by
  simp [World.ip, Multiset.count_singleton]

end AutomorphicUninduction
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace AutomorphicUninduction

theorem indUp_aux (W : World) (B : Basic) (L : W.Laws) (K : W.Calc) : W.IndUp := by
  intro p _ ι F E n m d x σ r ν hF hE hFE hst hn hσ hr hru hirr hind haut
  obtain ⟨s, w, hMs, hWs⟩ := haut
  have hEd : IsFiniteOverRat E := finiteDimensional_of_nice hE
  have hreps : Reps F E x := hind.1
  obtain ⟨hdim, -, -, hunr, hirrσ, hcrit, -⟩ := (B.ind p m F E (Fin d) x σ hEd hFE hσ).2 n r hr hind
  have hσu : IsUnramifiedAlmostEverywhere E σ := hunr.2 hru
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdim; omega
    · exact h
  have hcrit' := (hcrit hm hst (hirrσ hirr)).1 hirr
  obtain ⟨-, htr, -, -, -, -, -, hcj, hai, -⟩ := (K.m E hE p ι m {s} w σ hσ hσu).2 hMs
  obtain ⟨S, hS⟩ := L.ai F E hF hE hFE {s}
  have hMS : World.FrobeniusSatakeMatch ι S w r := (hai F (Fin d) x n r S hF hFE hr hind).1 hS
  have hmov : ∀ i, Moves (x i) E E := fun i =>
    ((B.gal.1 F E).2.2.2 hEd hFE).2.2.1.mp hst (x i) (hreps.1 i)
  have hconj := fun i => ((K.a E hE).1 {s}).2.2.2.2.2.2.2.2 E (x i) hE (hmov i)
  choose D hD using hconj
  have hD1 : ∀ i, ∃ t, D i = {t} := fun i => Multiset.card_eq_one.mp ((hD i).2.1.trans (by simp))
  choose t ht using hD1
  obtain ⟨S', hS'⟩ := L.bc F E hF hE hFE S
  have hsum : S' = ∑ i, D i := (K.k F E hF hE hFE {s} S hS).2 (Fin d) x D S' hst hreps (fun i => (hD i).1) hS'
  have hpx := L.px2 F E hF hE hFE S S S' {s} hS' hS
  have hkey : ∀ i, t i = s ↔ ∀ g ∈ Gal E, trc (conjugateRep (x i) σ) g = trc σ g := by
    intro i
    obtain ⟨hcr, -, -, -, hcu⟩ := (B.ops p m E σ hEd hσ).2.2.2.1 (x i) E (hmov i)
    have hcu := hcu hσu
    have hMt : World.FrobeniusSatakeMatch ι {t i} w (conjugateRep (x i) σ) := (hcj E (x i) {t i} hE (hmov i)).1 (ht i ▸ (hD i).1)
    constructor
    · rintro h
      rw [h] at hMt
      exact (htr m _ hcr hcu).1 hMt
    · intro h
      have h2 := (htr m _ hcr hcu).2 h
      have h3 := (((K.m E hE p ι m {t i} w (conjugateRep (x i) σ) hcr hcu).2 hMt).2.2.1 {s} w h2).1 rfl
      exact Multiset.singleton_inj.mp h3
  obtain ⟨i0, hi0, -⟩ := hreps.2 1 (one_mem _)
  have hx0 : x i0 ∈ Gal E := by simpa using hi0
  have hkey2 : ∀ i, (∀ g ∈ Gal E, trc (conjugateRep (x i) σ) g = trc σ g) ↔ i = i0 := by
    intro i
    constructor
    · intro h
      apply hcrit' i i0
      intro g hg
      rw [h g hg, trace_conjugateRep hσ hx0 hg]
    · rintro rfl g hg
      exact trace_conjugateRep hσ hx0 hg
  have hip : World.ip S S = 1 := by
    rw [← hpx, hsum, innerProduct_finset_sum_left]
    simp_rw [ht, innerProduct_singleton_singleton]
    rw [Finset.sum_congr rfl (fun i _ => by rw [if_congr ((hkey i).trans (hkey2 i)) rfl rfl])]
    simp
  have hS0 : S ≠ 0 := by
    rintro rfl
    simp [World.ip] at hip
  obtain ⟨π, rfl⟩ := ((K.a F hF).1 S).2.2.1 hS0 hip
  refine ⟨π, w, hMS, ?_⟩
  intro j
  rw [L.inductionInfinityType₂ F E hF hE hFE {s} {π} hS (Fin d) x hreps]
  have hterm : ∀ i, World.isobaricInfinityType ({s} : W.I E) ((ι.toRingHom.comp j).comp (x i : Qb →+* Qb)) =
      (ν (j.comp (x i : Qb →+* Qb))).map fun m : ℤ => (w : ℂ) / 2 - m := fun i => by
    rw [RingHom.comp_assoc]; exact hWs _
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm

end AutomorphicUninduction
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace AutomorphicUninduction
variable {W : World}

theorem almostEverywhere_and_intro {q1 q2 : Ideal Zb → Prop} (h1 : AEv q1) (h2 : AEv q2) : AEv fun P => q1 P ∧ q2 P := by
  obtain ⟨B1, h1⟩ := h1
  obtain ⟨B2, h2⟩ := h2
  exact ⟨B1 ∪ B2, fun P hP hoff => ⟨h1 P hP (fun p hp => hoff p (Finset.mem_union_left _ hp)),
    h2 P hP (fun p hp => hoff p (Finset.mem_union_right _ hp))⟩⟩

theorem eta_one {η : AbsGaloisRat → ℂˣ} {H : Subgroup AbsGaloisRat} (hmul : ∀ a ∈ H, ∀ b ∈ H, η (a * b) = η a * η b) : η 1 = 1 := by
  have h := hmul 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  exact (mul_eq_left.mp h.symm)

theorem eta_pow {η : AbsGaloisRat → ℂˣ} {H : Subgroup AbsGaloisRat} (hmul : ∀ a ∈ H, ∀ b ∈ H, η (a * b) = η a * η b) {g : AbsGaloisRat}
    (hg : g ∈ H) (k : ℕ) : η (g ^ k) = η g ^ k := by
  induction k with
  | zero => simp [eta_one hmul]
  | succ k ih => rw [pow_succ, hmul _ (pow_mem hg k) _ hg, ih, pow_succ]

theorem isConstantSignCharacter_up (B : Basic) {L K : Fld} (hL : Nice L) (hK : Nice K) (hLK : L ≤ K) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter L η) :
    IsConstantSignCharacter K η := by
  obtain ⟨hmul, ⟨N, hN, hLN, hNη⟩, hcc⟩ := hη
  have hKd := finiteDimensional_of_nice hK
  have hGKL : Gal K ≤ Gal L := ((B.gal.1 L K).1).2 hLK
  have hP : GalP K ≤ GalP L := sup_le_sup_right hGKL _
  refine ⟨fun a ha b hb => hmul a (hP ha) b (hP hb), ⟨N ⊔ K, (B.gal.1 N K).2.2.1 hN hKd, le_sup_right, ?_⟩, hcc⟩
  intro g hg
  rw [(B.gal.1 N K).2.1] at hg
  exact hNη g hg.1

theorem polarised_baseChange (B : Basic) {L K : Fld} (hL : Nice L) (hK : Nice K) (hLK : L ≤ K) {A : W.I L} {A' : W.I K}
    (hbc : World.IsBC A A') {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter L η) (hP : World.IsConjugateSelfDualTwist A η) : World.IsConjugateSelfDualTwist A' η := by
  intro c hc
  obtain ⟨hmul, ⟨N, hN, hLN, hNη⟩, -⟩ := hη
  have hLd := finiteDimensional_of_nice hL
  have hKd := finiteDimensional_of_nice hK
  have hGKL : Gal K ≤ Gal L := ((B.gal.1 L K).1).2 hLK
  have hGP : Gal L ≤ GalP L := le_sup_left
  have hmovK : Moves c K K := (((B.cm.2.2.2.2 K hKd).2.2.2 hK).2 c hc).1
  have hmovL : Moves c L L := (((B.cm.2.2.2.2 L hLd).2.2.2 hL).2 c hc).1
  have hbc' := ((B.frob K hKd).2.2 _ hbc).2
  have hin := (B.frob N hN).2.1
  obtain ⟨B0, h0⟩ := almostEverywhere_and_intro (almostEverywhere_and_intro (hP c hc) hbc) (almostEverywhere_and_intro hbc' hin)
  refine ⟨B0, fun P hPm hoff f' hf' => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := h0 P hPm hoff
  obtain ⟨f, hf⟩ := ((B.frob L hLd).1 P hPm).2.2.2.1
  have hfi := (((B.frob L hLd).1 P hPm).2.2.2.2.1 K hKd hLK).2 f f' hf hf'
  have hqK := ((B.frob K hKd).1 P hPm).2.2.2.2.2.1 c K hmovK
  have hqL := ((B.frob L hLd).1 P hPm).2.2.2.2.2.1 c L hmovL
  have hres : resDeg K (c • P) / resDeg L (c • P) = resDeg K P / resDeg L P := by
    unfold resDeg; rw [hqK.2.1, hqK.2.2.1, hqL.2.1]
  have hη' : (η f'⁻¹ : ℂ) = (η f⁻¹ : ℂ) ^ (resDeg K P / resDeg L P) := by
    set e := resDeg K P / resDeg L P
    have hu : f'⁻¹ * f ^ e ∈ GalP L := hGP (mul_mem (inv_mem (hGKL hf'.1)) (pow_mem hf.1 e))
    have hfe : f'⁻¹ = (f'⁻¹ * f ^ e) * f⁻¹ ^ e := by rw [inv_pow, mul_assoc, mul_inv_cancel, mul_one]
    rw [hfe, hmul _ hu _ (pow_mem (hGP (inv_mem hf.1)) e), hNη _ (h4 hfi), one_mul,
      eta_pow hmul (hGP (inv_mem hf.1)) e, Units.val_pow_eq_pow_val]
  rw [h3 c, hres, h1 f hf, h2, Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro z hz
  simp only [Function.comp, hη', mul_pow, inv_pow]

end AutomorphicUninduction
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace AutomorphicUninduction

theorem unind_aux (W : World) (B : Basic) (L : W.Laws) (K : W.Calc) (c : W.Cusp) : W.UninducingProperty := by
  intro p _ ι b hG Lf M n m d x σ r π w hLf hM hLM hst hσ hσirr hr hru hind hMπ hAlg hReg hPol
  have hLd := finiteDimensional_of_nice hLf
  have hMd := finiteDimensional_of_nice hM
  have hreps : Reps Lf M x := hind.1
  have hGML : Gal M ≤ Gal Lf := ((B.gal.1 Lf M).1).2 hLM
  obtain ⟨hdim, htrr, hsumr, hunr, -, -, -⟩ := (B.ind p m Lf M (Fin d) x σ hMd hLM hσ).2 n r hr hind
  have hσu : IsUnramifiedAlmostEverywhere M σ := hunr.2 hru
  have hmov : ∀ i, Moves (x i) M M := fun i =>
    ((B.gal.1 Lf M).2.2.2 hMd hLM).2.2.1.mp hst (x i) (hreps.1 i)
  obtain ⟨hrM, -, -, hruM⟩ := (B.ops p n Lf r hLd hr).2.2.2.2.2 M hMd hLM
  have hruM := hruM.1 hru
  obtain ⟨hrkπ, -, hunqπ, hbcM, -, -, -, -, -, -⟩ := (K.m Lf hLf p ι n {π} w r hr hru).2 hMπ
  have hn : 0 < n := by
    rw [← hrkπ]; simpa [World.rank] using ((L.bas Lf hLf) π).1
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdim; omega
    · exact h
  obtain ⟨S, hS⟩ := L.bc Lf M hLf hM hLM {π}
  have hMS : World.FrobeniusSatakeMatch ι S w r := (hbcM M S hM hLM).1 hS
  have hinf : ∀ j, World.isobaricInfinityType S j = World.isobaricInfinityType {π} j := L.baseChangeInput Lf M hLf hM hLM {π} S hS
  have hAlgS : World.Alg S w := fun j z hz => hAlg j z (hinf j ▸ hz)
  have hRegS : World.Reg S := fun j => hinf j ▸ hReg j
  have hPolS : World.IsPolarisedIf b S := fun hb => by
    obtain ⟨η, hη, hpf⟩ := hPol hb
    exact ⟨η, isConstantSignCharacter_up B hLf hM hLM hη, polarised_baseChange B hLf hM hLM hS hη hpf⟩
  obtain ⟨⟨r', s, σs, hSeq, hinj, hmem⟩, -⟩ := c p ι b hG M S w hM hAlgS hRegS hPolS
  have hcard : S.card = d := by
    have hipS := (((K.a M hM).1 S).2.2.2.1 hRegS).2
    obtain ⟨r'', hr''rep, hind''⟩ := (B.ind p n Lf M (Fin d) x r hMd hLM hrM).1 hreps
    obtain ⟨-, htr'', -, hunr'', -, -, -⟩ := (B.ind p n Lf M (Fin d) x r hMd hLM hrM).2 _ r'' hr''rep hind''
    have hru'' : IsUnramifiedAlmostEverywhere Lf r'' := hunr''.1 hruM
    obtain ⟨A', hA'⟩ := L.ai Lf M hLf hM hLM S
    obtain ⟨-, -, -, -, -, -, -, -, haiS, -⟩ := (K.m M hM p ι n S w r hrM hruM).2 hMS
    have hMA' : World.FrobeniusSatakeMatch ι A' w r'' := (haiS Lf (Fin d) x _ r'' A' hLf hLM hr''rep hind'').1 hA'
    have hsumπ : World.FrobeniusSatakeMatch ι (∑ _i : Fin d, ({π} : W.I Lf)) w r'' :=
      (K.s Lf hLf p ι _ w r'' (Fin d) (fun _ => n) (fun _ => r) (fun _ => {π}) hr''rep hru''
        (fun _ => ⟨hr, hru, hMπ⟩)).2 (fun g hg => by
          rw [htr'' g hg]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs with hc
          · exact trace_conjugateRep hr (hreps.1 i) hg
          · have hg' : g ∉ Gal M := fun h => hc ((hmov i g).1 h)
            rw [htrr g hg]
            refine (Finset.sum_eq_zero ?_).symm
            intro k _
            rw [if_neg (fun h => hg' ((hmov k g).2 h))])
    obtain ⟨-, -, hunq'', -⟩ := (K.m Lf hLf p ι _ A' w r'' hr''rep hru'').2 hMA'
    have hA'eq : A' = ∑ _i : Fin d, ({π} : W.I Lf) := (hunq'' _ w hsumπ).1 rfl
    have hpx := L.px2 Lf M hLf hM hLM {π} A' S S hS hA'
    rw [← hipS, hpx, hA'eq]
    simp [World.ip]
  have hr' : r' = d := by rw [← hcard, hSeq]; simp
  have htrS : ∀ g ∈ Gal M, trc r g = ∑ i, trc (σs i) g :=
    (K.s M hM p ι n w r (Fin r') (fun i => W.rk (s i)) σs (fun i => {s i}) hrM hruM
      (fun i => ⟨(hmem i).2.1, (hmem i).2.2.2.1, (hmem i).2.2.2.2⟩)).1 (hSeq ▸ hMS)
  have hsplit : IsSum (Gal M) r fun i => conjugateRep (x i) σ :=
    hsumr (Gal M) (fun i g hg => ⟨hGML hg, (hmov i g).1 hg⟩)
  have htrC : ∀ g ∈ Gal M, trc r g = ∑ i, trc (conjugateRep (x i) σ) g := fun g hg =>
    (((B.bn p n M r hMd hrM).2.2.2.2 (Fin d) (fun _ => m) _ hsplit).2.2.1 g hg).1
  have hjh := B.jh p M (Fin r') (Fin d) (fun i => W.rk (s i)) (fun _ => m) σs (fun i => conjugateRep (x i) σ) hMd
    (fun i => ⟨by simpa using ((L.bas M hM) (s i)).1, (hmem i).2.1⟩)
    (fun i => ⟨hm, ((B.ops p m M σ hMd hσ).2.2.2.1 (x i) M (hmov i)).1,
      ((B.ops p m M σ hMd hσ).2.2.2.1 (x i) M (hmov i)).2.1 hσirr⟩)
    (fun g hg => by rw [← htrS g hg, htrC g hg])
  obtain ⟨i0, hi0, -⟩ := hreps.2 1 (one_mem _)
  have hx0 : x i0 ∈ Gal M := by simpa using hi0
  obtain ⟨i1, -, htr1⟩ := hjh.2 (by simp [hr']) i0
  obtain ⟨-, htrs1, -⟩ := (K.m M hM p ι _ {s i1} w (σs i1) (hmem i1).2.1 (hmem i1).2.2.2.1).2 (hmem i1).2.2.2.2
  have hMs : World.FrobeniusSatakeMatch ι {s i1} w σ := (htrs1 m σ hσ hσu).2 (fun g hg => by
    rw [htr1 g hg, trace_conjugateRep hσ hx0 hg])
  refine ⟨s i1, hMs, (hmem i1).1, ?_, ?_⟩
  · obtain ⟨A'', hA''⟩ := L.ai Lf M hLf hM hLM {s i1}
    obtain ⟨-, -, -, -, -, -, -, -, hai, -⟩ := (K.m M hM p ι m {s i1} w σ hσ hσu).2 hMs
    have hMA : World.FrobeniusSatakeMatch ι A'' w r := (hai Lf (Fin d) x n r A'' hLf hLM hr hind).1 hA''
    have hAeq : {π} = A'' := (hunqπ A'' w hMA).1 rfl
    intro j
    have h := L.inductionInfinityType₂ Lf M hLf hM hLM {s i1} A'' hA'' (Fin d) x hreps j
    rw [← hAeq] at h
    simpa [World.isobaricInfinityType] using h.symm
  · intro P hP hsph
    have h := (L.bcx Lf M hLf hM hLM {π} S hS P hP (by simpa [World.isobaricSpherical] using hsph)).1
    exact h (s i1) (by rw [hSeq]; exact Multiset.mem_sum.mpr ⟨i1, Finset.mem_univ _, Multiset.mem_singleton_self _⟩)

end AutomorphicUninduction
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace World

theorem indUp (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) : W.IndUp :=
  AutomorphicUninduction.indUp_aux W B L K

theorem uninducingProperty_of (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (c : W.Cusp) : W.UninducingProperty :=
  AutomorphicUninduction.unind_aux W B L K c

end World
end RegularReciprocity

end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem finiteDimensional_field_of_nice {k : Fld} (h : Nice k) : IsFiniteOverRat k := by
  obtain ⟨_, _⟩ := h; infer_instance

theorem finiteDimensional_of_niceC {k : Fld} (h : IsCMNumberField₂ k) : IsFiniteOverRat k := by
  obtain ⟨_, _⟩ := h; infer_instance

theorem eps_one (B : Basic) (p : ℕ) [Fact p.Prime] : eps p 1 = 1 := by
  obtain ⟨h1, h2⟩ := ((B.ab.2 p).2.2.2.1 1 1)
  have : eps p 1 * eps p 1 = eps p 1 * 1 := by rw [mul_one, ← h1, mul_one]
  exact mul_left_cancel₀ h2 this

theorem eps_comm (B : Basic) (p : ℕ) [Fact p.Prime] (a b : AbsGaloisRat) :
    eps p (a * b * a⁻¹ * b⁻¹) = 1 := by
  have hm := fun x y => ((B.ab.2 p).2.2.2.1 x y).1
  have ha := hm a a⁻¹; have hb := hm b b⁻¹
  rw [mul_inv_cancel, eps_one B] at ha hb
  rw [hm, hm, hm]
  calc _ = (eps p a * eps p a⁻¹) * (eps p b * eps p b⁻¹) := by ring
    _ = 1 := by rw [← ha, ← hb, one_mul]

theorem regUp (H : Hodge) {p n : ℕ} [Fact p.Prime] {k : Kind} {F L : Fld} {μ : HTw p} {ρ : Rep p n}
    (hL : IsFiniteOverRat L) (hFL : F ≤ L) (h : RegGeom k F μ ρ) : RegGeom k L μ ρ :=
  regGeom_iff.2 ⟨H.res p n k F L μ ρ hL hFL (regGeom_iff.1 h).1, (regGeom_iff.1 h).2⟩

theorem irrInfUp {p n : ℕ} [Fact p.Prime] {F L : Fld} {ρ : Rep p n} (h : IrrInf F ρ)
    (hsub : ∀ g ∈ Gal L, eps p g = 1 → g ∈ Gal F) (hsub' : ∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal L) : IrrInf L ρ :=
  fun V hV => h V fun g hg he v hv => hV g (hsub' g hg he) he v hv

theorem irr_of_irrInf {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p n} (h : IrrInf F ρ) : Irr F ρ :=
  fun V hV => h V fun g hg _ v hv => hV g hg v hv

theorem cycUp (B : Basic) (p : ℕ) [Fact p.Prime] {F : Fld} (hF : Nice F) :
    IsCMNumberField₂ (F ⊔ cyc (2 * p)) ∧ IsFiniteOverRat (F ⊔ cyc (2 * p)) ∧ F ≤ F ⊔ cyc (2 * p) ∧
    (∀ z : Qb, z ^ (2 * p) = 1 → z ∈ F ⊔ cyc (2 * p)) ∧
    (∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal (F ⊔ cyc (2 * p))) ∧
    (∀ a ∈ Gal F, ∀ b ∈ Gal F, a * b * a⁻¹ * b⁻¹ ∈ Gal (F ⊔ cyc (2 * p))) ∧ Nice (F ⊔ cyc (2 * p)) := by
  obtain ⟨hcC, hcz, hceps, hmul, -, -⟩ := B.ab.2 p
  have hfF := finiteDimensional_field_of_nice hF
  have hfC := finiteDimensional_of_niceC hcC
  have hG := (B.gal.1 F (cyc (2 * p))).2.1
  have hf1 : IsFiniteOverRat (F ⊔ cyc (2 * p)) := (B.gal.1 F (cyc (2 * p))).2.2.1 hfF hfC
  have hC := (B.cm.2.2.2.2 _ hfC)
  have hCF := (B.cm.2.2.2.2 _ hfF)
  have h1 := (B.cm.2.2.2.2 _ hf1)
  have hNC : Nice (cyc (2 * p)) := (hC.2.2.1.1 hcC).1
  have hN1 : Nice (F ⊔ cyc (2 * p)) := by
    refine h1.1.2 fun c c' hc hc' => ?_
    rw [hG]; exact ⟨hCF.1.1 hF c c' hc hc', hC.1.1 hNC c c' hc hc'⟩
  refine ⟨h1.2.2.1.2 ⟨hN1, fun c hc hc1 => (hC.2.2.1.1 hcC).2 c hc ?_⟩, hf1, le_sup_left,
    fun z hz => (le_sup_right : cyc (2 * p) ≤ F ⊔ cyc (2 * p)) (hcz z hz), fun g hg he => ?_, fun a ha b hb => ?_, hN1⟩
  · rw [hG] at hc1; exact hc1.2
  · rw [hG]; exact ⟨hg, hceps g he⟩
  · rw [hG]; refine ⟨?_, hceps _ ?_⟩
    · exact (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).mul_mem ha hb) ((Gal F).inv_mem ha)) ((Gal F).inv_mem hb)
    · exact eps_comm B p a b

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem gal_sup_sub (B : Basic) (F C : Fld) : Gal (F ⊔ C) ≤ Gal F := by
  rw [(B.gal.1 F C).2.1]; exact inf_le_left

theorem redCls' (W : World) (B : Basic) (H : Hodge) (R : W.Red) (k : Kind) : W.RedCls k := by
  intro 𝒞 hG hUp hPA p n _ F ι μ ρ hF hn hreg hh
  obtain ⟨hinf, hC⟩ := hh
  obtain ⟨hC1, hfin1, hle, hz, heps, hcomm, hN1⟩ := cycUp B p hF
  have hinf1 : IrrInf (F ⊔ cyc (2 * p)) ρ :=
    irrInfUp hinf (fun g hg _ => gal_sup_sub B F _ hg) heps
  have hA1 : W.Aut (F ⊔ cyc (2 * p)) ι μ ρ :=
    R.desc k False 𝒞 hG hUp (fun _ _ _ _ _ _ _ _ _ _ h => h.elim) hPA p n (F ⊔ cyc (2 * p)) ι μ ρ hC1 hz hn
      (regUp H hfin1 hle hreg) hinf1 (hUp p n ι μ F _ ρ hF hN1 hle hC)
  exact R.ab p ι False hG F (F ⊔ cyc (2 * p)) n μ ρ hF hN1 hle hcomm hreg.rep hreg.unr (irr_of_irrInf hinf1)
    (fun j => (hreg.reg j).1) (fun h => h.elim) hA1

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem conjugateRep_inv_conjugateRep {p m : ℕ} [Fact p.Prime] (s : AbsGaloisRat) (σ : Rep p m) : conjugateRep s⁻¹ (conjugateRep s σ) = σ := by
  funext g; show σ _ = σ g; congr 1; group

theorem intermediate_cyclotomic_field_props (B : Basic) (p : ℕ) [Fact p.Prime] {F K : Fld} (hF : Nice F) (hK : IsFiniteOverRat K) (hle : F ≤ K)
    (hsub : ∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal K) :
    Nice K ∧ Gal K ≤ Gal F ∧ (∀ s ∈ Gal F, Moves s K K) ∧ Stable (Gal F) K ∧
    (∀ a ∈ Gal F, ∀ b ∈ Gal F, a * b * a⁻¹ * b⁻¹ ∈ Gal K) := by
  have hfF := finiteDimensional_field_of_nice hF
  have hKF : Gal K ≤ Gal F := (B.gal.1 F K).1.2 hle
  have hcomm : ∀ a ∈ Gal F, ∀ b ∈ Gal F, a * b * a⁻¹ * b⁻¹ ∈ Gal K := fun a ha b hb =>
    hsub _ ((Gal F).mul_mem ((Gal F).mul_mem ((Gal F).mul_mem ha hb) ((Gal F).inv_mem ha)) ((Gal F).inv_mem hb))
      (eps_comm B p a b)
  have hnorm : ∀ s ∈ Gal F, ∀ g ∈ Gal K, s⁻¹ * g * s ∈ Gal K := fun s hs g hg => by
    have h1 := hcomm g⁻¹ ((Gal F).inv_mem (hKF hg)) s⁻¹ ((Gal F).inv_mem hs)
    have : s⁻¹ * g * s = g * (g⁻¹ * s⁻¹ * g⁻¹⁻¹ * s⁻¹⁻¹) := by group
    rw [this]; exact (Gal K).mul_mem hg h1
  have hmov : ∀ s ∈ Gal F, Moves s K K := fun s hs g => ⟨fun hg => hnorm s hs g hg, fun hg => by
    have := hnorm s⁻¹ ((Gal F).inv_mem hs) _ hg
    have e : s⁻¹⁻¹ * (s⁻¹ * g * s) * s⁻¹ = g := by group
    rwa [e] at this⟩
  have hCF := B.cm.2.2.2.2 _ hfF
  have hCK := B.cm.2.2.2.2 _ hK
  refine ⟨hCK.1.2 fun c c' hc hc' => hsub _ (hCF.1.1 hF c c' hc hc') ?_, hKF, hmov,
    ((B.gal.1 F K).2.2.2 hK hle).2.2.1.2 hmov, hcomm⟩
  rw [((B.ab.2 p).2.2.2.1 c c').1, B.cm.2.2.2.1 p c hc, B.cm.2.2.2.1 p c' hc']; ring

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem cliffCore (W : World) (B : Basic) (H : Hodge) (R : W.Red) (k : Kind) (hP : GeometricSummands k)
    {p n : ℕ} [Fact p.Prime] {F : Fld} {ι : Ql p ≃+* ℂ} {μ : HTw p} {r : Rep p n}
    (hF : Nice F) (hn : 0 < n) (hreg : RegGeom k F μ r) (hirr : Irr F r)
    (K : Fld) (m d : ℕ) (x : Fin d → AbsGaloisRat) (σ : Rep p m) (hK : IsFiniteOverRat K) (hle : F ≤ K)
    (hsub : ∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal K) (hm : 0 < m) (hσ : IsRep K σ) (hind : IsInd F K x σ r)
    (hyp : ∀ ν : HTw p, Nice K → Stable (Gal F) K → RegGeom k K ν σ → W.Aut K ι ν σ) : W.Aut F ι μ r := by
  obtain ⟨hNK, hKF, hmov, hst, -⟩ := intermediate_cyclotomic_field_props B p hF hK hle hsub
  have hfF := finiteDimensional_field_of_nice hF
  obtain ⟨hneq, -, hsumH, -⟩ := (B.ind p m F K (Fin d) x σ hK hle hσ).2 n r hreg.rep hind
  have hsumK : IsSum (Gal K) r fun i => conjugateRep (x i) σ := hsumH (Gal K) fun i g hg =>
    ⟨hKF hg, (hmov (x i) (hind.1.1 i) g).1 hg⟩
  have hgeo : Geo k K μ r := H.res p n k F K μ r hK hle (regGeom_iff.1 hreg).1
  obtain ⟨ν, hν⟩ := hP p n K (Fin d) (fun _ => m) μ r (fun i => conjugateRep (x i) σ) hK hsumK hgeo
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hneq; omega
    · exact h
  let i0 : Fin d := ⟨0, hd⟩
  let ν0 : HTw p := fun j => ν i0 (j.comp ((x i0)⁻¹ : AbsGaloisRat))
  have hg0 : Geo k K ν0 σ := by
    have := H.conj p m k K K (x i0)⁻¹ (ν i0) (conjugateRep (x i0) σ) hK hK (hmov _ ((Gal F).inv_mem (hind.1.1 i0))) (hν i0)
    rwa [conjugateRep_inv_conjugateRep] at this
  have hνi : ∀ i, ν i = fun j => ν0 (j.comp (x i : Qb →+* Qb)) := fun i =>
    (H.uniq p m k k K (ν i) _ (conjugateRep (x i) σ) hK (hν i)
      (H.conj p m k K K (x i) ν0 σ hK hK (hmov _ (hind.1.1 i)) hg0)).1
  have hμ : μ = fun j => ∑ i, ν i j :=
    (H.uniq p n k k K μ _ r hK hgeo (H.sum p n k K (Fin d) (fun _ => m) ν r _ hK hsumK hν)).1
  have hnd : ∀ j, (ν0 j).Nodup := fun j => by
    have h1 := (hreg.reg (j.comp ((x i0)⁻¹ : AbsGaloisRat))).1
    rw [hμ] at h1
    exact Multiset.nodup_of_le (Finset.single_le_sum (f := fun i => ν i (j.comp ((x i0)⁻¹ : AbsGaloisRat)))
      (fun i _ => Multiset.zero_le _) (Finset.mem_univ i0)) h1
  have hregσ : RegGeom k K ν0 σ := regGeom_iff.2 ⟨hg0, hnd⟩
  have hA := R.ind p ι F K n m d x σ r ν0 hF hNK hle hst hn hσ hreg.rep hreg.unr hirr hind (hyp ν0 hNK hst hregσ)
  have e : μ = fun j => ∑ i, ν0 (j.comp (x i : Qb →+* Qb)) := by
    rw [hμ]; funext j; exact Finset.sum_congr rfl fun i _ => by rw [hνi i]
  rw [e]; exact hA

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem irrInf_indOne (B : Basic) {p n m : ℕ} [Fact p.Prime] {F K : Fld} (x : Fin 1 → AbsGaloisRat) (σ : Rep p m) (r : Rep p n)
    (hKF : Gal K ≤ Gal F) (hind : IsInd F K x σ r) (hσ : IrrInf K σ) : IrrInf F r := by
  obtain ⟨hreps, e, he⟩ := hind
  let E := e.trans (LinearEquiv.funUnique (Fin 1) (Ql p) (Fin m → Ql p))
  have hx : x 0 ∈ Gal F := hreps.1 0
  intro V hV
  have hU : ∀ g ∈ Gal K, eps p g = 1 → ∀ u ∈ V.map E.toLinearMap, (σ g).val *ᵥ u ∈ V.map E.toLinearMap := by
    intro h hh heh u hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hg : x 0 * h * (x 0)⁻¹ ∈ Gal F :=
      (Gal F).mul_mem ((Gal F).mul_mem hx (hKF hh)) ((Gal F).inv_mem hx)
    have hm := fun a b => ((B.ab.2 p).2.2.2.1 a b).1
    have hx1 := hm (x 0) (x 0)⁻¹
    rw [mul_inv_cancel, eps_one B] at hx1
    have heg : eps p (x 0 * h * (x 0)⁻¹) = 1 := by
      rw [hm, hm, heh, mul_one, ← hx1]
    have hc : (x 0)⁻¹ * (x 0 * h * (x 0)⁻¹) * x 0 = h := by group
    have key := he _ hg v 0 0 (by rw [hc]; exact hh)
    rw [hc] at key
    refine ⟨(r (x 0 * h * (x 0)⁻¹)).val *ᵥ v, hV _ hg heg v hv, ?_⟩
    show e _ 0 = _
    rw [key]; rfl
  rcases hσ _ hU with h | h
  · left
    rw [← Submodule.map_bot E.toLinearMap] at h
    exact Submodule.map_injective_of_injective E.injective h
  · right
    have ht : Submodule.map E.toLinearMap ⊤ = ⊤ := by rw [Submodule.map_top]; exact LinearEquiv.range E
    rw [← ht] at h
    exact Submodule.map_injective_of_injective E.injective h

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem redAll' (W : World) (B : Basic) (H : Hodge) (R : W.Red) (k : Kind) : W.RedAll k := by
  intro hP hI p n _ F ι μ r hF hn hreg hirr
  obtain ⟨K, m, d, x, σ, hK, hle, hsub, hm, hσ, hinfσ, hind⟩ :=
    B.cliff p n F r (finiteDimensional_field_of_nice hF) hn hreg.rep hirr
  exact cliffCore W B H R k hP hF hn hreg hirr K m d x σ hK hle hsub hm hσ hind
    fun ν hNK _ hregσ => hI p m K ι ν σ hNK hm hregσ hinfσ

theorem redOdd' (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (R : W.Red) (k : Kind) : W.RedOdd k := by
  intro hP hI
  refine ⟨?_, ?_⟩
  · intro p n _ F ι μ r hF hn hreg hh
    obtain ⟨hodd, hirr, hpa⟩ := hh
    obtain ⟨K, m, d, x, σ, hK, hle, hsub, hm, hσ, hinfσ, hind⟩ :=
      B.cliff p n F r (finiteDimensional_field_of_nice hF) hn hreg.rep hirr
    refine cliffCore W B H R k hP hF hn hreg hirr K m d x σ hK hle hsub hm hσ hind fun ν hNK _ hregσ => ?_
    obtain ⟨hom, hpaσ⟩ := (B.pol p n F r hF hn hreg.rep hirr).2.2 hodd hpa K m d x σ hNK hle hsub hσ hind
    exact hI p m K ι ν σ hNK hm hregσ ⟨hinfσ, (B.pol p m K σ hNK hm hσ (irr_of_irrInf hinfσ)).2.1 hom hpaσ⟩
  · intro p n _ F ι μ r hF hn hreg hh
    obtain ⟨h2, hirr, polarization_condition⟩ := hh
    obtain ⟨K, m, d, x, σ, hK, hle, hsub, hm, hσ, hinfσ, hind⟩ :=
      B.cliff p n F r (finiteDimensional_field_of_nice hF) hn hreg.rep hirr
    have hneq := ((B.ind p m F K (Fin d) x σ hK hle hσ).2 n r hreg.rep hind).1
    simp only [Fintype.card_fin] at hneq
    have hdm : d = 1 ∨ m = 1 := by
      have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
      rcases Nat.lt_or_ge m 2 with h | h
      · right; omega
      · left
        have : d * 2 ≤ d * m := Nat.mul_le_mul_left d h
        omega
    rcases hdm with rfl | rfl
    · exact hI p n F ι μ r hF hn hreg ⟨irrInf_indOne B x σ r ((B.gal.1 F K).1.2 hle) hind hinfσ, polarization_condition⟩
    · exact cliffCore W B H R k hP hF hn hreg hirr K 1 d x σ hK hle hsub hm hσ hind
        fun ν hNK _ hregσ => L.char K hNK p ι ν σ ((H.kind p 1 k K ν σ hK).2 (regGeom_iff.1 hregσ).1)

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem commutator_mem_of_index_le_two (S : Subgroup AbsGaloisRat) (h : ∀ a b : AbsGaloisRat, a ∉ S → b ∉ S → a * b ∈ S) (a b : AbsGaloisRat) :
    a * b * a⁻¹ * b⁻¹ ∈ S := by
  have hinv : ∀ x, x ∉ S → x⁻¹ ∉ S := fun x hx hx' => hx (by simpa using S.inv_mem hx')
  have hl : ∀ x y, x ∈ S → y ∉ S → x * y ∉ S := fun x y hx hy hxy =>
    hy (by simpa using S.mul_mem (S.inv_mem hx) hxy)
  have hr : ∀ x y, x ∉ S → y ∈ S → x * y ∉ S := fun x y hx hy hxy =>
    hx (by simpa using S.mul_mem hxy (S.inv_mem hy))
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exact S.mul_mem (S.mul_mem (S.mul_mem ha hb) (S.inv_mem ha)) (S.inv_mem hb)
  · exact h _ _ (hr _ _ (hl _ _ ha hb) (S.inv_mem ha)) (hinv _ hb)
  · exact S.mul_mem (h _ _ (hr _ _ ha hb) (hinv _ ha)) (S.inv_mem hb)
  · exact h _ _ (hl _ _ (h _ _ ha hb) (hinv _ ha)) (hinv _ hb)

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem fieldF1 (B : Basic) (p : ℕ) [Fact p.Prime] {n : ℕ} {F : Fld} {ρ : Rep p n} (hF : Nice F) (hr : IsRep F ρ)
    (hinf : IrrInf F ρ) : ∃ F1 E : Fld, IsCMNumberField₂ F1 ∧ IsFiniteOverRat F1 ∧ F ≤ F1 ∧ (∀ z : Qb, z ^ (2 * p) = 1 → z ∈ F1) ∧
    IrrInf F1 ρ ∧ (∀ a ∈ Gal F, ∀ b ∈ Gal F, a * b * a⁻¹ * b⁻¹ ∈ Gal F1) ∧ Nice F1 ∧ ImSplit p E ∧ E ≤ F1 := by
  obtain ⟨hC', hfin', hle', hz', heps', hcomm', hN'⟩ := cycUp B p hF
  set F' := F ⊔ cyc (2 * p) with hF'
  have hfF := finiteDimensional_field_of_nice hF
  have hinf' : IrrInf F' ρ :=
    irrInfUp hinf (fun g hg _ => (by rw [(B.gal.1 F _).2.1]; exact inf_le_left : Gal F' ≤ Gal F) hg) heps'
  have hr' : IsRep F' ρ := ((B.ops p n F ρ hfF hr).2.2.2.2.2 F' hfin' hle').1
  obtain ⟨Fav, hfav, hleav, hstav, hfr⟩ := B.frattiniAvoid p n F' hfin' ρ hr'
  obtain ⟨E, hE, hE2, g0, hg0, hg0E⟩ := B.quad p Fav (Fact.out) hfav
  have hfE : IsFiniteOverRat E := finiteDimensional_of_niceC hE.1
  have hG1 := (B.gal.1 F' E).2.1
  have hf1 : IsFiniteOverRat (F' ⊔ E) := (B.gal.1 F' E).2.2.1 hfin' hfE
  have hgav : Gal Fav ≤ Gal F' := (B.gal.1 F' Fav).1.2 hleav
  have hdisj : (F' ⊔ E) ⊓ Fav = F' := by
    refine ((B.gal.2.2.2 F' Fav (F' ⊔ E) hfav hf1 hleav le_sup_left hstav).2 fun g hg => ?_)
    by_cases hgE : g ∈ Gal E
    · exact ⟨g, by rw [hG1]; exact ⟨hg, hgE⟩, by simp⟩
    · refine ⟨g * g0, by rw [hG1]; exact ⟨(Gal F').mul_mem hg (hgav hg0), hE2 g g0 hgE hg0E⟩, ?_⟩
      have : (g * g0)⁻¹ * g = g0⁻¹ := by group
      rw [this]; exact (Gal Fav).inv_mem hg0
  have hinf1 : IrrInf (F' ⊔ E) ρ := by
    intro V hV
    refine hinf' V fun g hg he v hv => ?_
    obtain ⟨h, hh, hρ, heh⟩ := hfr (F' ⊔ E) hf1 le_sup_left hdisj g hg
    rw [← hρ]; exact hV h hh (heh.trans he) v hv
  have hCE := B.cm.2.2.2.2 _ hfE
  have hM' := B.cm.2.2.2.2 _ hfin'
  have h1 := B.cm.2.2.2.2 _ hf1
  have hNE : Nice E := (hCE.2.2.1.1 hE.1).1
  have hN1 : Nice (F' ⊔ E) := h1.1.2 fun c c' hc hc' => by
    rw [hG1]; exact ⟨hM'.1.1 hN' c c' hc hc', hCE.1.1 hNE c c' hc hc'⟩
  refine ⟨F' ⊔ E, E, h1.2.2.1.2 ⟨hN1, fun c hc hc1 => (hM'.2.2.1.1 hC').2 c hc ?_⟩, hf1, hle'.trans le_sup_left,
    fun z hz => (le_sup_left : F' ≤ F' ⊔ E) (hz' z hz), hinf1, fun a ha b hb => ?_, hN1, hE, le_sup_right⟩
  · rw [hG1] at hc1; exact hc1.1
  · rw [hG1]; exact ⟨hcomm' a ha b hb, commutator_mem_of_index_le_two _ hE2 a b⟩

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

def IsPolarisationMultiplier {p n : ℕ} [Fact p.Prime] (F : Fld) (ρ : Rep p n) (χ : AbsGaloisRat → (Ql p)ˣ) : Prop :=
  (∀ a ∈ GalP F, ∀ b ∈ GalP F, χ (a * b) = χ a * χ b) ∧ (∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ c = χ c') ∧
    IsRep F (chRep χ) ∧ ∀ c, IsComplexConjugationElement c → (∃ X : GL (Fin n) (Ql p), X.valᵀ = X.val ∧
      ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = (χ g : Ql p) • X.val) ∧
      ∀ τ, IsTens (Gal F) ρ (conjugateRep c ρ) τ → ∃ (τ' : Rep p (n * n - 1)), IsSum (I := Bool) (d := fun b => cond b 1 (n * n - 1))
        (Gal F) τ fun b => match b with | true => chRep χ | false => τ'

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem rep_inv {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p n} (hr : IsRep F ρ) {g : AbsGaloisRat} (hg : g ∈ Gal F) :
    ρ g⁻¹ = (ρ g)⁻¹ := by
  have h1 : ρ 1 = 1 := by
    have := hr.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    simpa using this.symm
  have := hr.1 g hg g⁻¹ ((Gal F).inv_mem hg)
  rw [mul_inv_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem trc_conj_eq_mul_trc_inv {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p n} (hr : IsRep F ρ) {g c : AbsGaloisRat} (hg : g ∈ Gal F)
    (X : GL (Fin n) (Ql p)) (z : Ql p) (hX : (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = z • X.val) :
    trc ρ (c * g * c) = z * trc ρ g⁻¹ := by
  have hB : (ρ (c * g * c)).val = (X⁻¹).val * ((ρ g)⁻¹).valᵀ * ((ρ g).valᵀ * X.val * (ρ (c * g * c)).val) := by
    have e1 : ((ρ g)⁻¹).valᵀ * (ρ g).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    have e2 : (X⁻¹).val * X.val = 1 := Units.inv_mul X
    calc (ρ (c * g * c)).val = (X⁻¹).val * (((ρ g)⁻¹).valᵀ * (ρ g).valᵀ) * X.val * (ρ (c * g * c)).val := by
          rw [e1, Matrix.mul_one, e2, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  unfold trc
  rw [hB, hX, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, rep_inv hr hg, Matrix.trace_mul_cycle,
    Units.mul_inv, Matrix.one_mul, Matrix.trace_transpose]

theorem polIf (B : Basic) {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p n} {χ : AbsGaloisRat → (Ql p)ˣ} (ι : Ql p ≃+* ℂ)
    (hF : Nice F) (hr : IsRep F ρ) (hD : IsPolarisationMultiplier F ρ χ) (a : ℤ) (N : Fld) (hN : IsFiniteOverRat N) (hFN : F ≤ N)
    (hχN : ∀ g ∈ Gal N, (χ g : Ql p) = eps p g ^ a) : PolIf True F ι ρ := by
  obtain ⟨hχm, hχc, hχr, hX⟩ := hD
  have hne : ∀ g, eps p g ≠ 0 := fun g => ((B.ab.2 p).2.2.2.1 g g).2
  have hem : ∀ g h, eps p (g * h) = eps p g * eps p h := fun g h => ((B.ab.2 p).2.2.2.1 g h).1
  let e : AbsGaloisRat → (Ql p)ˣ := fun g => Units.mk0 (eps p g) (hne g)
  have hemu : ∀ g h, e (g * h) = e g * e h := fun g h => Units.ext (by simp [e, hem])
  let η : AbsGaloisRat → ℂˣ := fun g => Units.map ι.toRingHom.toMonoidHom (χ g * e g ^ (-a))
  intro _
  refine ⟨-a, η, ⟨fun x hx y hy => ?_, ⟨N, hN, hFN, fun g hg => ?_⟩, fun c c' hc hc' => ?_⟩, fun c hc g hg => ?_⟩
  · simp only [η]; rw [← map_mul, hχm x hx y hy, hemu, mul_zpow]; congr 1; ac_rfl
  · simp only [η]
    have : χ g = e g ^ a := Units.ext (by rw [hχN g hg, Units.val_zpow_eq_zpow_val]; rfl)
    rw [this, ← zpow_add, add_neg_cancel, zpow_zero, map_one]
  · simp only [η]
    have : e c = e c' := Units.ext (by simp [e, B.cm.2.2.2.1 p c hc, B.cm.2.2.2.1 p c' hc'])
    rw [hχc c c' hc hc', this]
  · obtain ⟨X, -, hXg⟩ := (hX c hc).1
    rw [trc_conj_eq_mul_trc_inv hr hg X _ (hXg g hg)]
    simp only [η, neg_neg]
    have : ι.symm ((Units.map ι.toRingHom.toMonoidHom (χ g * e g ^ (-a)) : ℂˣ) : ℂ) = (χ g : Ql p) * eps p g ^ (-a) := by
      rw [Units.coe_map]; simp [e, Units.val_zpow_eq_zpow_val]
    have h0 : eps p g ^ a * eps p g ^ (-a) = 1 := by rw [← zpow_add₀ (hne g), add_neg_cancel, zpow_zero]
    rw [this]
    linear_combination (-((χ g : Ql p) * trc ρ g⁻¹)) * h0

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical Matrix Topology
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem multiplier_deRham_of_polarised (B : Basic) (H : Hodge) {p n : ℕ} [Fact p.Prime] {k : Kind} {F : Fld} {μ : HTw p} {ρ : Rep p n}
    {χ : AbsGaloisRat → (Ql p)ˣ} (hF : Nice F) (hreg : RegGeom k F μ ρ) (hD : IsPolarisationMultiplier F ρ χ) : ∃ ν, Geo .dR F ν (chRep χ) := by
  obtain ⟨c, hc⟩ := B.cm.1
  have hfF := finiteDimensional_field_of_nice hF
  have hmov : Moves c F F := (((B.cm.2.2.2.2 F hfF).2.2.2 hF).2 c hc).1
  have hgeo : Geo .dR F μ ρ := (H.kind p n k F μ ρ hfF).2 (regGeom_iff.1 hreg).1
  have hgc := H.conj p n .dR F F c μ ρ hfF hfF hmov hgeo
  have hops := B.ops p n F ρ hfF hreg.rep
  have hrc : IsRep F (conjugateRep c ρ) := (hops.2.2.2.1 c F hmov).1
  obtain ⟨τ, hτ⟩ := (hops.1 n (conjugateRep c ρ) hrc).1
  have hgt := H.tens p n n .dR F μ _ ρ (conjugateRep c ρ) τ hfF hτ hgeo hgc
  obtain ⟨τ', hsum⟩ := (hD.2.2.2 c hc).2 τ hτ
  obtain ⟨ν, hν⟩ := H.subD p (n * n) F Bool _ _ τ _ hfF hsum hgt
  exact ⟨ν true, hν true⟩

theorem chiEps (B : Basic) (H : Hodge) {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p n} {χ : AbsGaloisRat → (Ql p)ˣ} {ν : HTw p}
    (hF : Nice F) (hD : IsPolarisationMultiplier F ρ χ) (hg : Geo .dR F ν (chRep χ)) :
    ∃ (a : ℤ) (N : Fld), IsFiniteOverRat N ∧ F ≤ N ∧ ∀ g ∈ Gal N, (χ g : Ql p) = eps p g ^ a := by
  have hfF := finiteDimensional_field_of_nice hF
  obtain ⟨F0, hR0, hle0, hG0⟩ := ((B.cm.2.2.2.2 F hfF).2.2.2 hF).1
  have hχm := hD.1
  have hsub : Gal F ≤ GalP F := le_sup_left
  have hop : IsOpen (Gal F : Set AbsGaloisRat) := (B.gal.2.1 F hfF).1
  let f : AbsGaloisRat → Matrix (Fin 1) (Fin 1) (Ql p) := fun g => (chRep χ g).val
  have hcont : ContinuousOn f (Gal F0) := by
    intro g0 hg0
    apply ContinuousAt.continuousWithinAt
    have hg0' : g0 ∈ GalP F := hG0 ▸ hg0
    have hc1 : ContinuousAt f (g0⁻¹ * g0) := by
      rw [inv_mul_cancel]; exact hD.2.2.1.2.continuousAt (hop.mem_nhds (one_mem _))
    have hcomp : ContinuousAt (fun g => f g0 * f (g0⁻¹ * g)) g0 :=
      continuousAt_const.mul (hc1.comp (continuous_const.mul continuous_id).continuousAt)
    refine hcomp.congr ?_
    have hmem : {g | g0⁻¹ * g ∈ Gal F} ∈ 𝓝 g0 := by
      apply (hop.preimage (continuous_const.mul continuous_id)).mem_nhds; simp [one_mem]
    filter_upwards [hmem] with g hg
    have := hχm g0 hg0' (g0⁻¹ * g) (hsub hg)
    simp only [mul_inv_cancel_left] at this
    simp only [f, chRep, this, map_mul, Units.val_mul]
  have hrep0 : IsRep F0 (chRep χ) := by
    refine ⟨fun x hx y hy => ?_, hcont⟩
    simp only [chRep]; rw [hχm x (hG0 ▸ hx) y (hG0 ▸ hy), map_mul]
  have hg0 := H.desc p 1 .dR F0 F ν (chRep χ) hfF hle0 hrep0 hg
  obtain ⟨a, N, hN, h0N, hN'⟩ := H.charR p F0 ν χ hR0 hg0
  refine ⟨a, N ⊔ F, (B.gal.1 N F).2.2.1 hN hfF, le_sup_right, fun g hg => hN' g ?_⟩
  rw [(B.gal.1 N F).2.1] at hg; exact hg.1

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem isDual_chRep_pointwise_inv {p : ℕ} [Fact p.Prime] (S : Subgroup AbsGaloisRat) (θ : AbsGaloisRat → (Ql p)ˣ) :
    IsDual S (chRep θ) (chRep fun g => (θ g)⁻¹) := by
  intro g _
  ext i j
  fin_cases i; fin_cases j
  simp [chRep, map_inv]

theorem tw_val {p n : ℕ} [Fact p.Prime] (θ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) (g : AbsGaloisRat) :
    (twRep θ ρ g).val = (θ g : Ql p) • (ρ g).val := by
  simp [twRep, Matrix.smul_eq_diagonal_mul]

theorem tw_cancel {p n : ℕ} [Fact p.Prime] (θ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) :
    twRep (fun g => (θ g)⁻¹) (twRep θ ρ) = ρ := by
  funext g; simp only [twRep]; rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem chRep_mul_eq_twRep {p : ℕ} [Fact p.Prime] (a b : AbsGaloisRat → (Ql p)ˣ) : chRep (fun g => a g * b g) = twRep a (chRep b) := by
  funext g; simp only [chRep, twRep, map_mul]

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem automorphic_over_extension_of_polarised (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (u : World.ClsUp) (k : Kind)
    (hPA : W.PotentialAutomorphyPolarised k) {p n : ℕ} [Fact p.Prime] {F F1 E : Fld} {ι : Ql p ≃+* ℂ} {μ ν : HTw p} {ρ : Rep p n}
    {χ : AbsGaloisRat → (Ql p)ˣ} (hF : Nice F) (hn : 0 < n) (hreg : RegGeom k F μ ρ) (hC1 : IsCMNumberField₂ F1) (hfin1 : IsFiniteOverRat F1)
    (hle : F ≤ F1) (hz : ∀ z : Qb, z ^ (2 * p) = 1 → z ∈ F1) (hinf1 : IrrInf F1 ρ) (hN1 : Nice F1) (hE : ImSplit p E)
    (hEF : E ≤ F1) (hD : IsPolarisationMultiplier F ρ χ) (hχ : Geo .dR F ν (chRep χ)) : W.Aut F1 ι μ ρ := by
  obtain ⟨hχm, hχc, hχr, hX⟩ := hD
  have hG1 : Gal F1 ≤ Gal F := (B.gal.1 F F1).1.2 hle
  have hGP : GalP F1 ≤ GalP F := sup_le_sup_right hG1 _
  have hne : ∀ g, eps p g ≠ 0 := fun g => ((B.ab.2 p).2.2.2.1 g g).2
  have hem : ∀ g h, eps p (g * h) = eps p g * eps p h := fun g h => ((B.ab.2 p).2.2.2.1 g h).1
  let ε : AbsGaloisRat → (Ql p)ˣ := fun g => (Units.mk0 (eps p g) (hne g))⁻¹ ^ (n - 1)
  have hεm : ∀ x y, ε (x * y) = ε x * ε y := fun x y => by
    simp only [ε]; rw [← mul_pow, ← mul_inv]; congr 2; exact Units.ext (by simp [hem])
  let χi : AbsGaloisRat → (Ql p)ˣ := fun g => (χ g)⁻¹
  let χ' : AbsGaloisRat → (Ql p)ˣ := fun g => ε g * χi g
  have hεv : ∀ g, (ε g : Ql p) = eps p g ^ (-((n - 1 : ℕ) : ℤ)) := fun g => by
    simp [ε, zpow_neg, zpow_natCast, inv_pow]
  have hεg : Geo .pcr F1 (fun _ => {-(-((n - 1 : ℕ) : ℤ))}) (chRep ε) :=
    (H.twist p).2 F1 F1 _ ε hfin1 le_rfl (fun g _ h _ => hεm g h) (fun g _ => hεv g)
  have hχ1 : Geo .dR F1 ν (chRep χ) := H.res p 1 .dR F F1 ν _ hfin1 hle hχ
  have hχi : Geo .dR F1 (fun j => (ν j).map (- ·)) (chRep χi) := H.dual p 1 .dR F1 ν _ _ hfin1 (isDual_chRep_pointwise_inv _ χ) hχ1
  obtain ⟨ν', hχ'⟩ : ∃ ν', Geo .dR F1 ν' (chRep χ') := ⟨_, by
    rw [show χ' = fun g => ε g * χi g from rfl, chRep_mul_eq_twRep]
    exact (H.twist p).1 1 .dR F1 _ (fun _ => -(-((n - 1 : ℕ) : ℤ))) ε (chRep χi) hfin1 hεg hχi⟩
  have hmul' : ∀ a ∈ GalP F1, ∀ b ∈ GalP F1, χ' (a * b) = χ' a * χ' b := fun x hx y hy => by
    simp only [χ', χi]; rw [hεm, hχm x (hGP hx) y (hGP hy), mul_inv]; ac_rfl
  have hcc' : ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ' c = χ' c' := fun c c' hc hc' => by
    have hec : Units.mk0 (eps p c) (hne c) = Units.mk0 (eps p c') (hne c') :=
      Units.ext (by simp [B.cm.2.2.2.1 p c hc, B.cm.2.2.2.1 p c' hc'])
    simp only [χ', χi, ε, hec, hχc c c' hc hc']
  obtain ⟨θ, b, hθ, hθc⟩ := H.thP p F1 E ν' χ' hC1 hE hEF hmul' hcc' hχ'
  have hg1 : Geo k F1 μ ρ := H.res p n k F F1 μ ρ hfin1 hle (regGeom_iff.1 hreg).1
  let μ' : HTw p := fun j => (μ j).map (· + b j)
  have hreg' : RegGeom k F1 μ' (twRep θ ρ) := regGeom_iff.2 ⟨(H.twist p).1 n k F1 μ b θ ρ hfin1 hθ hg1,
    fun j => (hreg.reg j).1.map (add_left_injective (b j))⟩
  have hinf' : IrrInf F1 (twRep θ ρ) := ((B.ops p n F1 ρ hfin1 hg1.rep).2.2.1 θ hθ.rep).2.2.2.2.1 hinf1
  have hpol0 : IsSymmetricPairingPolarised F1 (twRep θ ρ) := by
    intro c hc
    obtain ⟨X, hXs, hXg⟩ := (hX c hc).1
    refine ⟨X, hXs, fun g hg => ?_⟩
    rw [tw_val, tw_val, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hXg g (hG1 hg),
      smul_smul, smul_smul]
    congr 1
    have h := congrArg (fun u : (Ql p)ˣ => (u : Ql p)) (hθc c hc g hg)
    simp only [χ', χi, ε, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0] at h
    rw [h, mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]
  have hA := R.desc k True clsPol L.gal u.1 u.2.1 hPA p n F1 ι μ' (twRep θ ρ) hC1 hz hn hreg' hinf' hpol0
  have hθi : Geo .dR F1 (fun j => {-b j}) (chRep fun g => (θ g)⁻¹) := by
    have := H.dual p 1 .pcr F1 (fun j => {b j}) _ _ hfin1 (isDual_chRep_pointwise_inv _ θ) hθ
    simp only [Multiset.map_singleton] at this
    exact ((H.kind p 1 .dR F1 _ _ hfin1).1 this)
  have hU := (K.t F1 hN1).1 p ι n μ' (fun j => -b j) (twRep θ ρ) (fun g => (θ g)⁻¹) hreg'.rep hreg'.unr hθi hA
  rw [tw_cancel] at hU
  have e : (fun j => (μ' j).map (· + -b j)) = μ := by
    funext j; simp [μ', Multiset.map_map, Function.comp_def]
  rw [e] at hU; exact hU

end CyclotomicIrreducibleReduction
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace CyclotomicIrreducibleReduction

theorem redInf' (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (u : World.ClsUp)
    (k : Kind) : W.RedInf k := by
  intro hPA p n _ F ι μ ρ hF hn hreg hh
  obtain ⟨hinf, polarization_condition⟩ := hh
  have hirr := irr_of_irrInf hinf
  have hD : IsPolarisationMultiplier F ρ _ := (B.pol p n F ρ hF hn hreg.rep hirr).1 polarization_condition |>.choose_spec
  obtain ⟨ν, hχ⟩ := multiplier_deRham_of_polarised B H hF hreg hD
  obtain ⟨a, N, hN, hFN, hχN⟩ := chiEps B H hF hD hχ
  have hpI := polIf B ι hF hreg.rep hD a N hN hFN hχN
  obtain ⟨F1, E, hC1, hfin1, hle, hz, hinf1, hcomm, hN1, hE, hEF⟩ := fieldF1 B p hF hreg.rep hinf
  have hA1 := automorphic_over_extension_of_polarised W B H L K R u k hPA hF hn hreg hC1 hfin1 hle hz hinf1 hN1 hE hEF hD hχ (ι := ι)
  exact R.ab p ι True L.gal F F1 n μ ρ hF hN1 hle hcomm hreg.rep hreg.unr (irr_of_irrInf hinf1)
    (fun j => (hreg.reg j).1) hpI hA1

end CyclotomicIrreducibleReduction

theorem World.redInf (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (u : World.ClsUp)
    (k : Kind) : W.RedInf k := CyclotomicIrreducibleReduction.redInf' W B H L K R u k
theorem World.redOdd (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (u : World.ClsUp)
    (k : Kind) : W.RedOdd k := CyclotomicIrreducibleReduction.redOdd' W B H L R k
theorem World.redCls (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (u : World.ClsUp)
    (k : Kind) : W.RedCls k := CyclotomicIrreducibleReduction.redCls' W B H R k
theorem World.redAll (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (u : World.ClsUp)
    (k : Kind) : W.RedAll k := CyclotomicIrreducibleReduction.redAll' W B H R k

end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace InducedIrreducibility

theorem cc_fix (F : Fld) [NumberField F] (hF : IsTotallyReal F) (c : AbsGaloisRat) (hc : IsComplexConjugationElement c) :
    c ∈ Gal F := by
  obtain ⟨φ, hφ⟩ := hc
  intro x
  have hr : star (φ (x : Qb)) = φ (x : Qb) := by
    have h1 := hF.isReal (NumberField.InfinitePlace.mk (φ.comp (algebraMap F Qb)))
    rw [NumberField.InfinitePlace.isReal_mk_iff, NumberField.ComplexEmbedding.isReal_iff] at h1
    have h2 := RingHom.congr_fun h1 x
    simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using h2
  have : φ (c (x : Qb)) = φ (x : Qb) := by rw [hφ, hr]
  exact φ.injective this

theorem galP_eq_gal_of_isTotallyReal (F : Fld) [NumberField F] (hF : IsTotallyReal F) : GalP F = Gal F := by
  apply le_antisymm
  · refine sup_le le_rfl ?_
    rw [Subgroup.closure_le]
    intro c hc
    exact cc_fix F hF c hc
  · exact le_sup_left

def Hyp (u : Prop) (W : World) (k : Kind) : Prop := W.FontaineMazur₂ k Nice fun p n _ ι μ F ρ => IrrInf F ρ ∧ (u → IsPureWeight ι μ) ∧
  ∀ a ∈ GalP F, ∀ b ∈ GalP F, ρ (a * b) = ρ a * ρ b

def CmGoal (u : Prop) (W : World) (k : Kind) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p)
  (ρ : Rep p n), IsCMNumberField₂ F → 0 < n → RegGeom k F μ ρ → IrrInf F ρ → (u → IsPureWeight ι μ) → RealCyc p F → W.Aut F ι μ ρ

theorem trCase (u : Prop) (W : World) (k : Kind) (hy : Hyp u W k) (p n : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p)
    (ρ : Rep p n) [NumberField F] (hF : IsTotallyReal F) (hN : Nice F) (hn : 0 < n) (hg : RegGeom k F μ ρ)
    (hi : IrrInf F ρ) (hp : u → IsPureWeight ι μ) : W.Aut F ι μ ρ := by
  refine hy p n F ι μ ρ hN hn hg ⟨hi, hp, ?_⟩
  rw [galP_eq_gal_of_isTotallyReal F hF]
  exact hg.rep.1

theorem ofCm (W : World) (k : Kind) (hc : W.GaloisRepOfForms False → Hyp True W k → CmGoal True W k) : W.RedInd k := by
  intro hG hy0 p n _ F ι μ ρ hN hn hg ⟨hi, hp0, hr⟩
  have hy : Hyp True W k := fun p n _ F ι μ ρ hN hn hg ⟨hi, hp, hm⟩ => hy0 p n F ι μ ρ hN hn hg ⟨hi, hp trivial, hm⟩
  have hp : True → IsPureWeight ι μ := fun _ => hp0
  obtain ⟨hK, hF⟩ := hN
  rcases hF with hF | hF
  · exact trCase True W k hy p n F ι μ ρ hF ⟨hK, Or.inl hF⟩ hn hg hi hp
  · exact hc hG hy p n F ι μ ρ ⟨hK, hF⟩ hn hg hi hp hr

end InducedIrreducibility
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace InducedIrreducibility

theorem comm_mem (S : Subgroup AbsGaloisRat) (hq : ∀ a b : AbsGaloisRat, a ∉ S → b ∉ S → a * b ∈ S) (a b : AbsGaloisRat) :
    a * b * a⁻¹ * b⁻¹ ∈ S := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exact S.mul_mem (S.mul_mem (S.mul_mem ha hb) (S.inv_mem ha)) (S.inv_mem hb)
  · have h1 : a * b ∉ S := fun h => hb ((S.mul_mem_cancel_left ha).1 h)
    have h2 : a * b * a⁻¹ ∉ S := fun h => h1 ((S.mul_mem_cancel_right (S.inv_mem ha)).1 h)
    exact hq _ _ h2 (fun h => hb (by simpa using S.inv_mem h))
  · have h1 : a * b ∉ S := fun h => ha ((S.mul_mem_cancel_right hb).1 h)
    have h2 : a * b * a⁻¹ ∈ S := hq _ _ h1 (fun h => ha (by simpa using S.inv_mem h))
    exact S.mul_mem h2 (S.inv_mem hb)
  · have h1 : a * b ∈ S := hq _ _ ha hb
    have h2 : a * b * a⁻¹ ∉ S := fun h => ha (by simpa using S.inv_mem ((S.mul_mem_cancel_left h1).1 h))
    exact hq _ _ h2 (fun h => hb (by simpa using S.inv_mem h))

theorem finiteDimensional_field_of_niceC (F : Fld) (h : IsCMNumberField₂ F) : IsFiniteOverRat F := by
  obtain ⟨_, _⟩ := h
  infer_instance

theorem mem_gal_iff (F : Fld) (g : AbsGaloisRat) : g ∈ Gal F ↔ ∀ x ∈ F, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff F g

def EnlargedFieldHypotheses (p n : ℕ) [Fact p.Prime] (k : Kind) (F : Fld) (μ : HTw p) (ρ : Rep p n) : Prop :=
  ∃ E F1 : Fld, ImSplit p E ∧ E ≤ F1 ∧ F ≤ F1 ∧ IsCMNumberField₂ F1 ∧
    (∀ a ∈ Gal F, ∀ a' ∈ Gal F, a * a' * a⁻¹ * a'⁻¹ ∈ Gal F1) ∧ RegGeom k F1 μ ρ ∧ IrrInf F1 ρ ∧ RealCyc p F1

theorem enlField (B : Basic) (H : Hodge) (p n : ℕ) [Fact p.Prime] (k : Kind) (F : Fld) (μ : HTw p) (ρ : Rep p n)
    (hF : IsCMNumberField₂ F) (hg : RegGeom k F μ ρ) (hi : IrrInf F ρ) (hr : RealCyc p F) : EnlargedFieldHypotheses p n k F μ ρ := by
  have hfd : IsFiniteOverRat F := finiteDimensional_field_of_niceC F hF
  obtain ⟨Fav, hFav, hFFav, hst, hpr⟩ := B.frattiniAvoid p n F hfd ρ hg.rep
  obtain ⟨E, hE, hq, g0, hg0, hg0E⟩ := B.quad p Fav (Fact.out) hFav
  have hfdE : IsFiniteOverRat E := finiteDimensional_field_of_niceC E hE.1
  have hfd1 : IsFiniteOverRat (F ⊔ E) := (B.gal.1 F E).2.2.1 hfd hfdE
  have hgal : Gal (F ⊔ E) = Gal F ⊓ Gal E := (B.gal.1 F E).2.1
  have hle : Gal Fav ≤ Gal F := (B.gal.1 F Fav).1.2 hFFav
  have hdis : (F ⊔ E) ⊓ Fav = F := by
    refine ((B.gal.2.2.2 F Fav (F ⊔ E) hFav hfd1 hFFav le_sup_left hst)).2 ?_
    intro g hg
    by_cases hgE : g ∈ Gal E
    · refine ⟨g, ?_, ?_⟩
      · rw [hgal]; exact ⟨hg, hgE⟩
      · simp only [inv_mul_cancel]; exact (Gal Fav).one_mem
    · refine ⟨g * g0⁻¹, ?_, ?_⟩
      · rw [hgal]
        exact ⟨(Gal F).mul_mem hg ((Gal F).inv_mem (hle hg0)),
          hq _ _ hgE (fun h => hg0E (by simpa using (Gal E).inv_mem h))⟩
      · simpa [mul_assoc] using hg0
  have hpr1 := hpr (F ⊔ E) hfd1 le_sup_left hdis
  obtain ⟨hex, hcc, hj, heps, hfld⟩ := B.cm
  refine ⟨E, F ⊔ E, hE, le_sup_right, le_sup_left, ?_, ?_, ?_, ?_, ?_⟩
  · have hN : Nice F := by obtain ⟨a, b⟩ := hF; exact ⟨a, Or.inr b⟩
    have hNE : Nice E := by obtain ⟨a, b⟩ := hE.1; exact ⟨a, Or.inr b⟩
    refine (hfld (F ⊔ E) hfd1).2.2.1.2 ⟨(hfld (F ⊔ E) hfd1).1.2 fun c c' hc hc' => ?_, fun c hc h => ?_⟩
    · rw [hgal]; exact ⟨(hfld F hfd).1.1 hN c c' hc hc', (hfld E hfdE).1.1 hNE c c' hc hc'⟩
    · rw [hgal] at h; exact ((hfld F hfd).2.2.1.1 hF).2 c hc h.1
  · intro a ha a' ha'
    rw [hgal]
    refine ⟨?_, comm_mem (Gal E) hq a a'⟩
    exact (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).mul_mem ha ha') ((Gal F).inv_mem ha)) ((Gal F).inv_mem ha')
  · have h1 := regGeom_iff.1 hg
    exact regGeom_iff.2 ⟨H.res p n k F (F ⊔ E) μ ρ hfd1 le_sup_left h1.1, h1.2⟩
  · intro V hV
    refine hi V fun g hg he v hv => ?_
    obtain ⟨h, hh, hρ, he'⟩ := hpr1 g hg
    rw [← hρ]
    exact hV h hh (he'.trans he) v hv
  · intro c hc
    obtain ⟨h0, he0, hx0⟩ := hr c hc
    have hcc1 : c * c = 1 := (hcc c hc).1
    have hgF : c * h0 ∈ Gal F := by
      rw [mem_gal_iff]
      intro x hx
      show c (h0 x) = x
      rw [hx0 x hx]
      have := congrArg (fun s : AbsGaloisRat => s x) hcc1
      simpa using this
    obtain ⟨h', hh', -, he'⟩ := hpr1 _ hgF
    have hmul := fun a b => ((B.ab.2 p).2.2.2.1 a b).1
    refine ⟨c * h', ?_, fun x hx => ?_⟩
    · rw [hmul, he', hmul, he0, heps p c hc]; ring
    · show c (h' x) = c x
      rw [(mem_gal_iff _ _).1 hh' x hx]

end InducedIrreducibility
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace InducedIrreducibility

def CmAutomorphyOverEnlargedField (u : Prop) (W : World) (k : Kind) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F E : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p)
  (ρ : Rep p n), IsCMNumberField₂ F → ImSplit p E → E ≤ F → 0 < n → RegGeom k F μ ρ → IrrInf F ρ → (u → IsPureWeight ι μ) → RealCyc p F →
  W.Aut F ι μ ρ

theorem irr_of_inf {p n : ℕ} [Fact p.Prime] (F : Fld) (ρ : Rep p n) (h : IrrInf F ρ) : Irr F ρ := by
  intro V hV
  exact h V fun g hg _ v hv => hV g hg v hv

theorem cm_automorphy_of_enlargedField (u : Prop) (W : World) (B : Basic) (H : Hodge) (R : W.Red) (k : Kind) (hG : W.GaloisRepOfForms False)
    (he : CmAutomorphyOverEnlargedField u W k) : CmGoal u W k := by
  intro p n _ F ι μ ρ hF hn hg hi hp hr
  obtain ⟨E, F1, hE, hEF, hFF, hF1, hab, hg1, hi1, hr1⟩ := enlField B H p n k F μ ρ hF hg hi hr
  have hN : Nice F := by obtain ⟨a, b⟩ := hF; exact ⟨a, Or.inr b⟩
  have hN1 : Nice F1 := by obtain ⟨a, b⟩ := hF1; exact ⟨a, Or.inr b⟩
  exact R.ab p ι False hG F F1 n μ ρ hN hN1 hFF hab hg.rep hg.unr (irr_of_inf F1 ρ hi1) (fun j => (hg.reg j).1)
    (fun h => h.elim) (he p n F1 E ι μ ρ hF1 hE hEF hn hg1 hi1 hp hr1)

end InducedIrreducibility
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace InducedIrreducibility

theorem twRep_inv {p n : ℕ} [Fact p.Prime] (θ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) : twRep θ⁻¹ (twRep θ ρ) = ρ := by
  funext g
  simp only [twRep, Pi.inv_apply, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

def TwAut (W : World) (p n : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n) : Prop :=
  ∃ (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ), IsRep F (chRep θ) ∧ IsUnramifiedAlmostEverywhere F (chRep θ) ∧
    Geo .dR F (fun j => {-a j}) (chRep θ⁻¹) ∧ IsRep F (chRep θ⁻¹) ∧ IsUnramifiedAlmostEverywhere F (chRep θ⁻¹) ∧
    W.Aut F ι (fun j => (μ j).map (· + a j)) (twRep θ ρ)

theorem automorphic_of_twist (W : World) (B : Basic) (K : W.Calc) (p n : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p)
    (ρ : Rep p n) (hF : Nice F) (hr : IsRep F ρ) (hu : IsUnramifiedAlmostEverywhere F ρ) (h : TwAut W p n F ι μ ρ) : W.Aut F ι μ ρ := by
  obtain ⟨θ, a, hθr, hθu, hθg, hθr', hθu', haut⟩ := h
  have hfd : IsFiniteOverRat F := by obtain ⟨_, _⟩ := hF; infer_instance
  have hops := (B.ops p n F ρ hfd hr).2.2.1 θ hθr
  have h1 := (K.t F hF).1 p ι n (fun j => (μ j).map (· + a j)) (fun j => -a j) (twRep θ ρ) θ⁻¹ hops.1 (hops.2.2.2.2.2.2 hu hθu)
    hθg haut
  rw [twRep_inv] at h1
  convert h1 using 2 with j
  simp only [Multiset.map_map, Function.comp_def, add_neg_cancel_right, Multiset.map_id']

end InducedIrreducibility
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace InducedIrreducibility

theorem complexConj_mem_galP (F : Fld) (c : AbsGaloisRat) (hc : IsComplexConjugationElement c) : c ∈ GalP F :=
  le_sup_right (a := Gal F) (Subgroup.subset_closure hc)

theorem conj_iff (S : Subgroup AbsGaloisRat) (t y : AbsGaloisRat) (ht : t ∈ S) : t⁻¹ * y * t ∈ S ↔ y ∈ S := by
  rw [S.mul_mem_cancel_right ht, S.mul_mem_cancel_left (S.inv_mem ht)]

def IsTotallyRealSubfieldData (p : ℕ) [Fact p.Prime] (F F0 : Fld) (h : AbsGaloisRat) : Prop :=
  IsTotallyRealNumberField F0 ∧ F0 ≤ F ∧ Gal F0 = GalP F ∧ eps p h = 1 ∧ h ∈ Gal F0 ∧ h ∉ Gal F ∧ Reps F0 F ![1, h] ∧
    Stable (Gal F0) F ∧ ∀ c, IsComplexConjugationElement c → (∀ x ∈ F, h x = c x) ∧ c * h ∈ Gal F

theorem exists_isTotallyRealSubfieldData (B : Basic) (p : ℕ) [Fact p.Prime] (F : Fld) (hF : IsCMNumberField₂ F) (hr : RealCyc p F) :
    ∃ F0 h, IsTotallyRealSubfieldData p F F0 h := by
  have hfd : IsFiniteOverRat F := finiteDimensional_field_of_niceC F hF
  obtain ⟨⟨c, hc⟩, hcc, hj, heps, hfld⟩ := B.cm
  have hN : Nice F := by obtain ⟨a, b⟩ := hF; exact ⟨a, Or.inr b⟩
  obtain ⟨⟨F0, hR, hle, hG0⟩, hmv⟩ := (hfld F hfd).2.2.2 hN
  obtain ⟨h, he, hx⟩ := hr c hc
  have hcF : c ∉ Gal F := ((hfld F hfd).2.2.1.1 hF).2 c hc
  have hch : ∀ c', IsComplexConjugationElement c' → (∀ x ∈ F, h x = c' x) ∧ c' * h ∈ Gal F := by
    intro c' hc'
    have hcc' : c * c' ∈ Gal F := (hfld F hfd).1.1 hN c c' hc hc'
    have hx' : ∀ x ∈ F, h x = c' x := by
      intro x hxF
      rw [hx x hxF]
      have h1 := (mem_gal_iff F _).1 hcc' x hxF
      have h2 := congrArg (fun s : AbsGaloisRat => s x) (hcc c hc).1
      simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply] at h1 h2
      have h3 := congrArg (fun s : AbsGaloisRat => s (c' x)) (hcc c hc).1
      simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply] at h3
      have := congrArg c h1
      exact this.symm.trans h3
    refine ⟨hx', (mem_gal_iff F _).2 fun x hxF => ?_⟩
    show c' (h x) = x
    rw [hx' x hxF]
    have h2 := congrArg (fun s : AbsGaloisRat => s x) (hcc c' hc').1
    simpa using h2
  have hcP : ∀ c', IsComplexConjugationElement c' → c' ∈ Gal F0 := fun c' hc' => hG0 ▸ complexConj_mem_galP F c' hc'
  have hhF : h ∉ Gal F := fun hh => hcF (by
    have := (Gal F).mul_mem (hch c hc).2 ((Gal F).inv_mem hh)
    simpa using this)
  have hh0 : h ∈ Gal F0 := by
    have h1 : c * h ∈ Gal F0 := by rw [hG0]; exact Subgroup.mem_sup_left (hch c hc).2
    have := (Gal F0).mul_mem ((Gal F0).inv_mem (hcP c hc)) h1
    simpa using this
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (hcc c hc).1
  refine ⟨F0, h, hR, hle, hG0, he, hh0, hhF, ⟨?_, ?_⟩, ?_, hch⟩
  · intro i; fin_cases i
    · exact (Gal F0).one_mem
    · exact hh0
  · intro g hg
    rcases (hmv c hc).2 g (hG0 ▸ hg) with hgF | hgF
    · refine ⟨0, by simpa using hgF, fun i hi => ?_⟩
      fin_cases i
      · rfl
      · exfalso; apply hhF
        have := (Gal F).mul_mem hgF ((Gal F).inv_mem hi)
        simpa using this
    · refine ⟨1, ?_, fun i hi => ?_⟩
      · have := (Gal F).mul_mem ((Gal F).inv_mem (hch c hc).2) hgF
        simpa [mul_assoc] using this
      · fin_cases i
        · exfalso; apply hcF
          have := (Gal F).mul_mem hgF ((Gal F).inv_mem (by simpa using hi : g ∈ Gal F))
          simpa using this
        · rfl
  · refine (((B.gal.1 F0 F).2.2.2 hfd hle).2.2.1).2 fun s hs g => ?_
    rcases (hmv c hc).2 s (hG0 ▸ hs) with hsF | hsF
    · exact (conj_iff (Gal F) s g hsF).symm
    · have e1 : (c * s)⁻¹ * (c * g * c⁻¹) * (c * s) = s⁻¹ * g * s := by group
      have e2 : c * g * c⁻¹ = c⁻¹ * g * c := by rw [hci]
      rw [← e1, conj_iff (Gal F) _ _ hsF, e2]
      exact (hmv c hc).1 g

theorem geoInd (B : Basic) (H : Hodge) {p m n d : ℕ} [Fact p.Prime] (F0 F : Fld) (hfd : IsFiniteOverRat F) (hle : F0 ≤ F)
    (x : Fin d → AbsGaloisRat) (hmv : ∀ i, Moves (x i) F F) (σ : Rep p m) (X : Rep p n) (hσ : IsRep F σ) (hX : IsRep F0 X)
    (hind : IsInd F0 F x σ X) (k : Kind) (ν : HTw p) (hg : Geo k F ν σ) :
    Geo k F0 (fun j => ∑ i, ν (j.comp (x i : Qb →+* Qb))) X := by
  have hGle : Gal F ≤ Gal F0 := (B.gal.1 F0 F).1.2 hle
  have hA := ((B.ind p m F0 F (Fin d) x σ hfd hle hσ).2 n X hX hind).2.2.1 (Gal F)
    (fun i g hg => ⟨hGle hg, (hmv i g).1 hg⟩)
  have hsum := H.sum p n k F (Fin d) (fun _ => m) (fun i j => ν (j.comp (x i : Qb →+* Qb))) X
    (fun i => conjugateRep (x i) σ) hfd hA (fun i => H.conj p m k F F (x i) ν σ hfd hfd (hmv i) hg)
  exact H.desc p n k F0 F _ X hfd hle hX hsum

theorem cluster_nodup (s t : Multiset ℤ) (A M : ℤ) (hs : s.Nodup) (ht : t.Nodup) (hsM : ∀ x ∈ s, |x| ≤ M)
    (htM : ∀ x ∈ t, |x| ≤ M) (hA : M < A) : (s.map (· + A) + t.map (· + -A)).Nodup := by
  rw [Multiset.Nodup.add_iff (hs.map (add_left_injective A)) (ht.map (add_left_injective (-A))),
    Multiset.disjoint_left]
  intro z hz hz'
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 hz'
  have h1 := abs_le.1 (hsM x hx)
  have h2 := abs_le.1 (htM y hy)
  omega

theorem theta_h (H : Hodge) {p : ℕ} [Fact p.Prime] (F : Fld) (hfd : IsFiniteOverRat F) (θ : AbsGaloisRat → (Ql p)ˣ)
    (a : (Qb →+* Ql p) → ℤ) (hg : Geo .pcr F (fun j => {a j}) (chRep θ)) (c h : AbsGaloisRat) (hch : ∀ x ∈ F, h x = c x)
    (hc : ∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = -a j) (j : Qb →+* Ql p) :
    a (j.comp (h : Qb →+* Qb)) = -a j := by
  have := (H.uniq p 1 .pcr .pcr F _ _ _ hfd hg hg).2 (j.comp (h : Qb →+* Qb)) (j.comp (c : Qb →+* Qb))
    (fun x hx => by simp [hch x hx])
  rw [← hc j]
  simpa using this

def indWt {p : ℕ} [Fact p.Prime] (μ : HTw p) (a : (Qb →+* Ql p) → ℤ) (h : AbsGaloisRat) : HTw p :=
  fun j => (μ j).map (· + a j) + (μ (j.comp (h : Qb →+* Qb))).map (· + a (j.comp (h : Qb →+* Qb)))

theorem pure_ind (B : Basic) (H : Hodge) {p : ℕ} [Fact p.Prime] (F : Fld) (hfd : IsFiniteOverRat F) (ι : Ql p ≃+* ℂ)
    (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ) (hg : Geo .pcr F (fun j => {a j}) (chRep θ))
    (hc : ∀ c, IsComplexConjugationElement c → ∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = -a j) (h : AbsGaloisRat)
    (hch : ∀ c, IsComplexConjugationElement c → ∀ x ∈ F, h x = c x) (μ : HTw p) (hp : IsPureWeight ι μ) : IsPureWeight ι (indWt μ a h) := by
  obtain ⟨w, hw⟩ := hp
  refine ⟨w, fun j j' hjj' => ?_⟩
  obtain ⟨c, hcc, hcj⟩ := B.cm.2.2.1 (ι.toRingHom.comp j)
  have hj' : j' = j.comp (c : Qb →+* Qb) := by
    ext x; apply ι.injective; rw [hjj' x]; exact (hcj x).symm
  have e1 : a j' = -a j := by rw [hj']; exact hc c hcc j
  have e2 : a (j.comp (h : Qb →+* Qb)) = -a j := theta_h H F hfd θ a hg c h (hch c hcc) (hc c hcc) j
  have e3 : a (j'.comp (h : Qb →+* Qb)) = a j := by
    rw [theta_h H F hfd θ a hg c h (hch c hcc) (hc c hcc) j', e1, neg_neg]
  have m1 := hw j j' hjj'
  have m2 := hw (j.comp (h : Qb →+* Qb)) (j'.comp (h : Qb →+* Qb)) (fun x => hjj' (h x))
  simp only [indWt, e1, e2, e3, m1, m2, Multiset.map_add, Multiset.map_map, Function.comp_def]
  congr 1 <;> refine Multiset.map_congr rfl fun x _ => ?_ <;> ring

end InducedIrreducibility
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace InducedIrreducibility
open World

theorem algReg (W : World) {p : ℕ} [Fact p.Prime] {k : Fld} (ι : Ql p ≃+* ℂ) (π : W.C k) (w : ℤ) (ν : HTw p)
    (hW : WtI (W := W) ι ({π} : W.I k) w ν) (hν : ∀ j, (ν j).Nodup) : Alg (W := W) ({π} : W.I k) w ∧ Reg (W := W) ({π} : W.I k) := by
  have hj : ∀ j : Qb →+* ℂ, ι.toRingHom.comp ((ι.symm.toRingHom).comp j) = j := by
    intro j; ext x; simp
  constructor
  · intro j z hz
    rw [← hj j, hW] at hz
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨m, rfl⟩
  · intro j
    rw [← hj j, hW]
    refine (hν _).map fun a b h => ?_
    simpa using h

theorem automorphic_over_totallyReal_subfield (u : Prop) (W : World) (k : Kind) (hy : Hyp u W k) {p n : ℕ} [Fact p.Prime] (F0 : Fld) (ι : Ql p ≃+* ℂ)
    (ν : HTw p) (X : Rep p n) (hR : IsTotallyRealNumberField F0) (hn : 0 < n) (hg : RegGeom k F0 ν X) (hi : IrrInf F0 X)
    (hp : u → IsPureWeight ι ν) : W.Aut F0 ι ν X := by
  obtain ⟨hK, hF⟩ := hR
  exact trCase u W k hy p n F0 ι ν X hF ⟨hK, Or.inl hF⟩ hn hg hi hp

theorem exists_form_of_induced_automorphic (W : World) (R : W.Red) (hG : W.GaloisRepOfForms False) {p n m d : ℕ} [Fact p.Prime] (F0 F : Fld)
    (ι : Ql p ≃+* ℂ) (x : Fin d → AbsGaloisRat) (σ : Rep p m) (X : Rep p n) (ν : HTw p) (h0 : Nice F0) (h1 : Nice F)
    (hle : F0 ≤ F) (hst : Stable (Gal F0) F) (hσ : IsRep F σ) (hσi : Irr F σ) (hX : IsRep F0 X) (hXu : IsUnramifiedAlmostEverywhere F0 X)
    (hind : IsInd F0 F x σ X) (hν : ∀ j, (ν j).Nodup) (ha : W.Aut F0 ι ν X) :
    ∃ (π : W.C F0) (w : ℤ) (s : W.C F), WtI (W := W) ι ({π} : W.I F0) w ν ∧ FrobeniusSatakeMatch (W := W) ι ({s} : W.I F) w σ ∧
      (∀ j : Qb →+* ℂ, ∑ i, W.inf s (j.comp (x i : Qb →+* Qb)) = W.inf π j) := by
  obtain ⟨π, w, hM, hW⟩ := ha
  obtain ⟨hA, hRg⟩ := algReg W ι π w ν hW hν
  obtain ⟨s, hs, -, hsum, -⟩ := R.unind p ι False hG F0 F n m d x σ X π w h0 h1 hle hst hσ hσi hX hXu hind hM hA hRg
    (fun h => h.elim)
  exact ⟨π, w, s, hW, hs, hsum⟩

end InducedIrreducibility
end RegularReciprocity
end
end
section
open scoped NumberField Classical Matrix Topology
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace PolarisationSign
open CyclotomicIrreducibleReduction

theorem multiplier_deRham_of_tensor_summand (B : Basic) (H : Hodge) {p n : ℕ} [Fact p.Prime] {k : Kind} {F : Fld} {μ : HTw p} {ρ : Rep p n}
    {χ : AbsGaloisRat → (Ql p)ˣ} (hF : Nice F) (hreg : RegGeom k F μ ρ)
    (hT : ∀ c, IsComplexConjugationElement c → ∀ τ, IsTens (Gal F) ρ (conjugateRep c ρ) τ → ∃ (τ' : Rep p (n * n - 1)),
      IsSum (I := Bool) (d := fun b => cond b 1 (n * n - 1)) (Gal F) τ fun b => match b with | true => chRep χ | false => τ') :
    ∃ ν, Geo .dR F ν (chRep χ) := by
  obtain ⟨c, hc⟩ := B.cm.1
  have hfF := finiteDimensional_field_of_nice hF
  have hmov : Moves c F F := (((B.cm.2.2.2.2 F hfF).2.2.2 hF).2 c hc).1
  have hgeo : Geo .dR F μ ρ := (H.kind p n k F μ ρ hfF).2 (regGeom_iff.1 hreg).1
  have hgc := H.conj p n .dR F F c μ ρ hfF hfF hmov hgeo
  have hops := B.ops p n F ρ hfF hreg.rep
  have hrc : IsRep F (conjugateRep c ρ) := (hops.2.2.2.1 c F hmov).1
  obtain ⟨τ, hτ⟩ := (hops.1 n (conjugateRep c ρ) hrc).1
  have hgt := H.tens p n n .dR F μ _ ρ (conjugateRep c ρ) τ hfF hτ hgeo hgc
  obtain ⟨τ', hsum⟩ := hT c hc τ hτ
  obtain ⟨ν, hν⟩ := H.subD p (n * n) F Bool _ _ τ _ hfF hsum hgt
  exact ⟨ν true, hν true⟩

theorem deRham_char_potentially_eq_cyclotomic_pow (B : Basic) (H : Hodge) {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p n} {χ : AbsGaloisRat → (Ql p)ˣ} {ν : HTw p}
    (hF : Nice F) (hχm : ∀ a ∈ GalP F, ∀ b ∈ GalP F, χ (a * b) = χ a * χ b)
    (hχr : IsRep F (chRep χ)) (hg : Geo .dR F ν (chRep χ)) :
    ∃ (a : ℤ) (N : Fld), IsFiniteOverRat N ∧ F ≤ N ∧ ∀ g ∈ Gal N, (χ g : Ql p) = eps p g ^ a := by
  have hfF := finiteDimensional_field_of_nice hF
  obtain ⟨F0, hR0, hle0, hG0⟩ := ((B.cm.2.2.2.2 F hfF).2.2.2 hF).1
  have hsub : Gal F ≤ GalP F := le_sup_left
  have hop : IsOpen (Gal F : Set AbsGaloisRat) := (B.gal.2.1 F hfF).1
  let f : AbsGaloisRat → Matrix (Fin 1) (Fin 1) (Ql p) := fun g => (chRep χ g).val
  have hcont : ContinuousOn f (Gal F0) := by
    intro g0 hg0
    apply ContinuousAt.continuousWithinAt
    have hg0' : g0 ∈ GalP F := hG0 ▸ hg0
    have hc1 : ContinuousAt f (g0⁻¹ * g0) := by
      rw [inv_mul_cancel]; exact hχr.2.continuousAt (hop.mem_nhds (one_mem _))
    have hcomp : ContinuousAt (fun g => f g0 * f (g0⁻¹ * g)) g0 :=
      continuousAt_const.mul (hc1.comp (continuous_const.mul continuous_id).continuousAt)
    refine hcomp.congr ?_
    have hmem : {g | g0⁻¹ * g ∈ Gal F} ∈ 𝓝 g0 := by
      apply (hop.preimage (continuous_const.mul continuous_id)).mem_nhds; simp [one_mem]
    filter_upwards [hmem] with g hg
    have := hχm g0 hg0' (g0⁻¹ * g) (hsub hg)
    simp only [mul_inv_cancel_left] at this
    simp only [f, chRep, this, map_mul, Units.val_mul]
  have hrep0 : IsRep F0 (chRep χ) := by
    refine ⟨fun x hx y hy => ?_, hcont⟩
    simp only [chRep]; rw [hχm x (hG0 ▸ hx) y (hG0 ▸ hy), map_mul]
  have hg0 := H.desc p 1 .dR F0 F ν (chRep χ) hfF hle0 hrep0 hg
  obtain ⟨a, N, hN, h0N, hN'⟩ := H.charR p F0 ν χ hR0 hg0
  refine ⟨a, N ⊔ F, (B.gal.1 N F).2.2.1 hN hfF, le_sup_right, fun g hg => hN' g ?_⟩
  rw [(B.gal.1 N F).2.1] at hg; exact hg.1

end PolarisationSign
end RegularReciprocity
end
end
section
open scoped NumberField
open NumberField DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace PolarisationSign

theorem exists_ext_irreducible_imaginary_split (B : Basic) (p : ℕ) [Fact p.Prime] {n : ℕ} {F : Fld} {ρ : Rep p n} (hF : Nice F) (hr : IsRep F ρ)
    (hi : Irr F ρ) : ∃ F1 E : Fld, IsCMNumberField₂ F1 ∧ IsFiniteOverRat F1 ∧ F ≤ F1 ∧ Irr F1 ρ ∧ Nice F1 ∧ ImSplit p E ∧ E ≤ F1 := by
  have hfF := CyclotomicIrreducibleReduction.finiteDimensional_field_of_nice hF
  obtain ⟨Fav, hfav, hle, hst, hfr⟩ := B.frattiniAvoid p n F hfF ρ hr
  obtain ⟨E, hE, hidx, t, ht, htE⟩ := B.quad p Fav (Fact.out) hfav
  have hfE : IsFiniteOverRat E := CyclotomicIrreducibleReduction.finiteDimensional_of_niceC hE.1
  have hG := B.gal.1 F E
  have hfL : IsFiniteOverRat (F ⊔ E) := hG.2.2.1 hfF hfE
  have hGL : Gal (F ⊔ E) = Gal F ⊓ Gal E := hG.2.1
  have htF : t ∈ Gal F := (B.gal.1 F Fav).1.2 hle ht
  have hmeet : (F ⊔ E) ⊓ Fav = F := by
    refine ((B.gal.2.2.2 F Fav (F ⊔ E) hfav hfL hle le_sup_left hst).2 fun g hg => ?_)
    by_cases hgE : g ∈ Gal E
    · refine ⟨g, ?_, ?_⟩
      · rw [hGL]; exact Subgroup.mem_inf.mpr ⟨hg, hgE⟩
      · rw [inv_mul_cancel]; exact one_mem _
    · refine ⟨g * t⁻¹, ?_, ?_⟩
      · rw [hGL]
        exact Subgroup.mem_inf.mpr ⟨(Gal F).mul_mem hg ((Gal F).inv_mem htF), hidx g t⁻¹ hgE (fun h => htE (by have h2 := (Gal E).inv_mem h; rwa [inv_inv] at h2))⟩
      · simpa [mul_assoc] using ht
  have hirr : Irr (F ⊔ E) ρ := by
    intro V hV
    apply hi V
    intro g hg v hv
    obtain ⟨h, hh, hρh, -⟩ := hfr (F ⊔ E) hfL le_sup_left hmeet g hg
    rw [← hρh]
    exact hV h hh v hv
  have hcm := B.cm
  obtain ⟨_, _, _, _, hall⟩ := hcm
  have hNE : Nice E := ((hall E hfE).2.2.1.mp hE.1).1
  have hNL : Nice (F ⊔ E) := by
    refine (hall _ hfL).1.mpr fun c c' hc hc' => ?_
    rw [hGL]
    exact Subgroup.mem_inf.mpr ⟨(hall F hfF).1.mp hF c c' hc hc', (hall E hfE).1.mp hNE c c' hc hc'⟩
  have hCL : IsCMNumberField₂ (F ⊔ E) := by
    refine (hall _ hfL).2.2.1.mpr ⟨hNL, fun c hc h => ?_⟩
    rw [hGL] at h
    exact ((hall E hfE).2.2.1.mp hE.1).2 c hc (Subgroup.mem_inf.mp h).2
  exact ⟨F ⊔ E, E, hCL, hfL, le_sup_left, hirr, hNL, hE, le_sup_right⟩

end PolarisationSign
end RegularReciprocity
end
end
