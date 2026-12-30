import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.HomomorphismDivision
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Factors
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.QuasiLogarithmExistence
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.ShimuraTaniyama
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.AdeleTorsionPoint
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields

noncomputable section
namespace SteinbergForms.Deform
open Abelian Sections NumberField Filter SteinbergRankThree.Half MvPowerSeries
open scoped Classical

variable [Datum]

structure Lat where
  Λ : Submodule ℤ D
  [lattice : Λ.IsLattice ℚ]
  standard : Standard ℓ Λ

namespace Lat
attribute [instance] lattice

theorem leAt_iff {Λ Λ' : Submodule ℤ D} : LeAt ℓ Λ Λ' ↔ ∀ a, Λ.mkQ a ∈ tame Λ ℓ → Λ'.mkQ a ∈ tame Λ' ℓ :=
  ⟨fun h a ⟨k, c, e⟩ => let ⟨j, d, f⟩ := h (k • a) ((Submodule.Quotient.mk_eq_zero _).1 e); ⟨k * j, c.mul_left d, by rwa [mul_nsmul]⟩,
    fun h a m => h a ⟨1, by simp, by simpa⟩⟩

abbrev basic : Lat := ⟨Abelian.order, leAt_iff.2 fun _ => id, leAt_iff.2 fun _ => id⟩

theorem frame (L : Lat) (s) : (power s).Frame L.Λ ℓ fun i => Cyclic.gen ^ i.1 :=
  have h := order_frame s (Fact.out : ℓ.Prime)
  ⟨h.1, fun x => .trans ⟨leAt_iff.1 L.standard.2 _, leAt_iff.1 L.standard.1 _⟩ (h.2 x)⟩

theorem exists_nsmul (L L' : Lat) : ∃ k : ℕ, k.Coprime ℓ ∧ ∀ a ∈ L.Λ, k • a ∈ L'.Λ :=
  (exists_kill L.Λ L'.Λ.mkQ.toAddMonoidHom fun a m => leAt_iff.1 L'.standard.1 _ (L.standard.2 a m)).imp fun _ h =>
    ⟨h.1, fun a m => (Submodule.Quotient.mk_eq_zero _).1 (h.2 a m)⟩

theorem mul_mem_order {x : M} (h : IsIntegral ℤ x) : ∀ a ∈ Abelian.order, a * ofM x ∈ Abelian.order :=
  Submodule.span_le (p := Abelian.order.comap (.mulRight ℤ (ofM x : D))) |>.2 <| by
    rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨(k.1, k.2 * ⟨x, h⟩), by rw [LinearMap.mulRight_apply, mul_assoc, ← map_mul]; rfl⟩

end Lat

abbrev placeOf (e : Qbar →+* Cl) (K : Finset Qbar) : QPlace :=
  ⟨ℓ, Fact.out, NormedField.valuation.comap e, by simpa using inv_lt_one_of_one_lt₀ one_lt_ell, K⟩

structure Setup (c : Col) where
  e : Qbar →+* Cl
  e_embQ (a : F) : e (embeddingQbar c.1 (algebraMap F M a)) = algebraMap ℚ_[ℓ] _ (embL 0 a)
  K : Finset Qbar
  fr : Qbar →+* Qbar
  frobenius : (placeOf e K).Frobenius 1 fr
  θ : (M →+* Qbar) → ℕ → Qbar
  θ_near (σ j) : (placeOf e K).v (θ σ j - 1) ≤ (ℓ : NNReal)⁻¹
  Ω : (M →+* Qbar) → Qbar
  model (L : Lat) : Model (point {c}) L.Λ (placeOf e K)
  quasi (L : Lat) : (power {c}).Quasi fr (model L) (fun i => Cyclic.gen ^ i.1) θ Ω
  special : Special c (placeOf e K)
  π : F
  exp : ℕ
  exists_pow : ∃ k > 0, π = special.π ^ k
  isFrobenius : (power {c}).IsFrobenius (model .basic) (algebraMap F M π) exp
  turn_eq (σ : M →+* Qbar) : turn fr exp σ = σ
  φ : Germ Ix Ix (placeOf e K).ring
  lifts : (model .basic).Lifts (model .basic) (.diagonal fun i => type {c} i.1 (algebraMap F M π)) φ
  φ_near (i d) : (placeOf e K).v (coeff d (φ i - X i ^ ℓ ^ exp)).1 ≤ (placeOf e K).v ℓ

variable {c : Col}

@[simps] def rightHom (s : Set Col) (x : M) : (point s).Hom (point s) :=
  ⟨.mulRight ℚ (ofM x), .diagonal fun i => type s i.1 x, fun a => funext fun i => by
    simpa [Matrix.mulVec_diagonal] using (action s).emb_act x a i⟩

namespace Sections
variable {P : QPlace} {A : Torus D Ix} [A.Algebraic] {Λ Λ' : Submodule ℤ D} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] {X : Model A Λ P} {Y : Model A Λ' P}

omit [A.Algebraic] in
theorem addr_toTame {u f} (h : X.Extends Y u f) (a) : f.addr (toTame Λ P.p a) = toTame Λ' P.p (u.map a) :=
  congr($(Tame.hom_ext (Λ := Λ) (f := f.addr.comp (toTame Λ P.p)) (g := (toTame Λ' P.p).comp u.map.toAddMonoidHom) fun a m =>
    (toTame_eq_iff.2 ⟨0, by simp [toTame_eq m, h.addr a m, -Submodule.mkQ_apply]⟩).symm) a)

theorem hom_ext_germ {f g : X.fibre.Hom Y.fibre} (h : f.germ = g.germ) : f = g := sub_eq_zero.1 <| Scheme.Hom.ext_addr fun a => by_contra fun z => by
  have e : (f - g).germ = 0 := congr($((map_sub Scheme.Hom.pt f g).trans (sub_eq_zero.2 (Law.Pt.ext h))).germ)
  obtain ⟨H', h'⟩ := A.exists_ample Λ'
  obtain ⟨s, m, o, u⟩ := Y.fibre.separates h' 0 _ (Ne.symm z)
  obtain ⟨H, h, b⟩ := (f - g).regular h'
  obtain ⟨v, i, l⟩ := b {a}
  refine ((i a (by simp)).mul (u.map (f - g).germ.pull)).ne_zero congr($(X.fibre.eq_zero_of_jet h (l _ ⟨s, m, rfl⟩) (a := 0) ?_) a)
  simp [e, o]

end Sections

theorem exists_setup (e : Qbar →+* Cl) (h : ∀ a, e (embeddingQbar c.1 (algebraMap F M a)) = algebraMap ℚ_[ℓ] _ (embL 0 a)) : ∃ S : Setup c, S.e = e := by
  obtain ⟨K₁, a⟩ := exists_special c
  obtain ⟨K₂, b⟩ := (point {c}).exists_model Abelian.order
  obtain ⟨K, l, k⟩ := QPlace.exists_normal (K₁ ∪ K₂)
  obtain ⟨s⟩ := a (placeOf e K) (Finset.union_subset_left l) k ⟨rfl, fun a => by simp [h]⟩
  obtain ⟨fr, f⟩ := (placeOf e K).exists_frobenius
  obtain ⟨θ, Ω, t, q⟩ := (power {c}).exists_quasi (QPlace.separates_of_frobenius (P := placeOf e K) frob.toRingEquiv frob_spec) f (inv_pos.2 ell_pos)
  choose X q using fun L : Lat => q L.Λ _ (L.frame _) (b (placeOf e K) (Finset.union_subset_right l) _ L.standard.1 L.standard.2)
  obtain ⟨j, x⟩ := s.frobenius (X .basic) Lat.basic.standard
  obtain ⟨π, r, ψ, y, u, v, w⟩ := (q .basic).frobenius
  have same {π π' r} (x : (power {c}).IsFrobenius (X .basic) π r) (y : (power {c}).IsFrobenius (X .basic) π' r) : π = π' := by
    obtain ⟨f, a⟩ := (X .basic).exists_extends (X .basic) (rightHom _ π) (Lat.mul_mem_order x.integral)
    obtain ⟨g, b⟩ := (X .basic).exists_extends (X .basic) (rightHom _ π') (Lat.mul_mem_order y.integral)
    obtain ⟨ψ, l, i⟩ := x.exists_germ
    obtain ⟨χ, k, j⟩ := y.exists_germ
    obtain rfl : ψ = f.germ := l.unique (by unfold Model.Lifts; convert a.log; ext; simp [Matrix.diagonal_apply])
    obtain rfl : χ = g.germ := k.unique (by unfold Model.Lifts; convert b.log; ext; simp [Matrix.diagonal_apply])
    have : f.addr = g.addr := congr($(hom_ext_germ (f := f.map _) (g := g.map _) (i.trans j.symm)).addr)
    have := Tame.map_ext ℓ Abelian.order fun z => (addr_toTame a z).symm.trans (this ▸ addr_toTame b z)
    exact (ofM (B := D)).toRingHom.injective (by simpa using congr($this 1))
  let I : Ideal (placeOf e K).ring := ((placeOf e K).v.leIdeal ((placeOf e K).v ℓ)).comap (Subring.inclusion (S := (placeOf e K).ring) inf_le_left)
  have it (k : ℕ) : ∃ χ, (X .basic).Lifts (X .basic) (.diagonal fun i => type {c} i.1 (π ^ k)) χ ∧
      χ.map (Ideal.Quotient.mk I) = .pow (ℓ ^ (r * k)) := by
    induction k with
    | zero => exact ⟨.id, by simp [Model.Lifts], by ext1; simp⟩
    | succ k i =>
      obtain ⟨χ, a, b⟩ := i
      refine ⟨χ.comp ψ, by convert a.comp v; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal_mul, h, pow_succ], ?_⟩
      rw [Germ.map_comp, b, show ψ.map _ = .pow (ℓ ^ r) from ?_]
      · ext1; simp [← pow_mul, ← pow_add, mul_add, add_comm]
      rw [← Germ.map_pow (Ideal.Quotient.mk _)]; ext i d; exact Ideal.Quotient.eq.2 (w i d)
  obtain ⟨χ, a, b⟩ := it (s.exp * j)
  have z := x.pow y.pos
  rw [mul_comm, ← pow_mul, ← map_pow] at z
  exact ⟨⟨e, h, K, fr, f, θ, t, Ω, X, q, s, _, _, ⟨_, Nat.mul_pos (Nat.pos_of_mul_pos_left x.pos) y.pos, rfl⟩, z,
    fun σ => by rw [turn, Function.iterate_mul]; exact Function.iterate_fixed (u σ) _, χ, same (y.pow x.pos) z ▸ a, fun i d => by
      rw [← Germ.map_pow (Ideal.Quotient.mk _)] at b; exact Ideal.Quotient.eq.1 congr(coeff d ($b i))⟩, rfl⟩

namespace Setup
variable (S : Setup c) {δ δ' : D'} {L L' : Lat}

abbrev P : QPlace := placeOf S.e S.K

instance : CharP S.P.Res ℓ := inferInstanceAs (CharP S.P.Res S.P.p)

abbrev X := S.model .basic

abbrev q : ℕ := ℓ ^ S.exp

abbrev rep := S.special.rep

abbrev law := S.X.fibre.law

def toCl : S.P.ring →+* Cl := S.e.comp S.P.ring.subtype

theorem log_eq (L) : (S.model L).log = S.X.log := Germ.ext fun i => ((S.quasi L).log i).trans ((S.quasi _).log i).symm

theorem lifts_iff {T ψ} : (S.model L).Lifts (S.model L') T ψ ↔ S.X.Lifts S.X T ψ := by rw [Model.Lifts, S.log_eq L, S.log_eq L']; rfl

theorem law_eq (L) : (S.model L).law = S.X.law := by
  have h := ((S.lifts_iff (L := L) (L' := .basic) (T := 1) (ψ := .id)).2 (by simp [Model.Lifts])).isHom
  have a := h.sum (.proj .inl) (.proj (σ := Ix ⊕ Ix) .inr)
  have b := congr($(h.pt.map_neg ⟨.id⟩).germ)
  simp only [Law.sum, Germ.id_comp, show (Germ.proj .inl).pair (.proj .inr) = (.id : Germ (Ix ⊕ Ix) _ S.P.ring) by ext1 (_ | _) <;> rfl,
    Germ.comp_id, Law.IsHom.pt_apply_germ, Law.Pt.germ_neg] at a b
  revert a b; rcases (S.model L).law; rcases S.X.law; simp +contextual

theorem fibre_law (L) : (S.model L).fibre.law = S.law := congr($(S.law_eq L).map S.P.res)

theorem φ_res : S.φ.map S.P.res = .pow S.q := by
  obtain ⟨ψ, l, e⟩ := S.isFrobenius.exists_germ
  rwa [S.lifts.unique (χ := ψ) (by convert l; rfl)]

@[simp] theorem rep_ofM (x : M) : S.rep (ofM x) = Alg.of Scal (ofM x) := by
  have := agree.injective ((S.special.agree_rep (ofM x)).trans (agree_ofM x).symm)
  rwa [Units.mul_inv_eq_iff_eq_mul, ← (S.special.commute x).eq, Units.mul_right_inj] at this

theorem rep_smul (a : F) (δ) : S.rep (a • δ) = Alg.of Scal (algebraMap F D a) * S.rep δ := by
  rw [Algebra.smul_def, map_mul, ← (ofM (B := D')).commutes, rep_ofM, AlgHom.commutes]

theorem exists_hom (h : IntegralAt ℓ (baseReducedNorm δ)) (s : ∀ a ∈ L.Λ, S.π • a ∈ L.Λ) (k : Carries L.Λ L'.Λ ℓ (S.rep δ)) :
    ∀ᶠ j : ℕ in atTop, ∃ f : (S.model L).fibre.Hom (S.model L').fibre, Multiplies (S.rep (S.π ^ j • δ)) f.addr := by
  obtain ⟨r, o, e⟩ := S.exists_pow
  filter_upwards [(tendsto_id.const_mul_atTop' o).eventually (S.special.exists_hom h)] with j h
  rw [pow_mul, ← e] at h
  refine h _ _ L.standard L'.standard (carries_iff.2 fun a m => ?_) _ _
  rw [S.rep_smul, ← mul_assoc, ← map_mul, ← Algebra.commutes, ← Algebra.smul_def, ← smul_iterate_apply]
  exact carries_iff.1 k _ (Set.MapsTo.iterate (f := (S.π • ·)) (s := (L.Λ : Set D)) s _ m)

def Acts (δ : D') (ψ : Germ Ix Ix S.P.Res) : Prop := S.law.IsHom S.law ψ ∧
  ∃ k : ℕ, k.Coprime ℓ ∧ ∃ f : S.X.fibre.Hom S.X.fibre, Multiplies (k • S.rep δ) f.addr ∧ Scheme.Hom.pt f = k • ⟨ψ⟩

def Lifts (γ : Γ) (j : ℕ) (ψ : Germ Ix Ix Cl) : Prop := (∃ 𝕜 : Coef, ∀ i d, coeff d (ψ i) ∈ 𝕜.int) ∧
  ∃ χ : Germ Ix Ix S.P.ring, S.Acts (S.π ^ j • γ.1.1) (χ.map S.P.res) ∧ ∃ ϖ, S.P.res ϖ = 0 ∧ ∀ i d, ‖coeff d (ψ i) - S.toCl (coeff d (χ i))‖₊ ≤ ‖S.toCl ϖ‖₊

theorem exists_acts (h : IntegralAt ℓ (baseReducedNorm δ)) : ∀ᶠ j : ℕ in atTop, ∃ ψ, S.Acts (S.π ^ j • δ) ψ := by
  obtain ⟨k, o, z⟩ := exists_kill Abelian.order ((toPoint Abelian.order).comp ((AddMonoidHom.mulRight (S.rep δ)).comp (Alg.of Scal).toAddMonoidHom))
    fun _ _ => Tame.exists_order _
  refine (S.exists_hom (δ := k • δ) (L := .basic) (L' := .basic) (h.imp fun j h => ⟨h.1, ?_⟩) (fun a m => ?_) (carries_iff.2 fun a m => ?_)).mono fun j ⟨f, m⟩ => ?_
  · rw [nsmul_eq_mul, map_mul, ← map_natCast (algebraMap F D'), baseReducedNorm_algebraMap, mul_left_comm]; exact ((isIntegral_natCast k).pow _).mul h.2
  · simpa [Algebra.smul_def, Algebra.commutes] using Lat.mul_mem_order S.isFrobenius.integral a m
  · rw [map_nsmul, mul_smul_comm, map_nsmul]; exact z a m
  have u := S.law.isUnit_mul_nat o
  obtain ⟨ψ, e⟩ : ∃ ψ, (S.law.mul k).comp ψ = f.germ := ⟨(S.law.mul k).inv.comp f.germ, by rw [← Germ.comp_assoc, Germ.comp_inv u, Germ.id_comp]⟩
  have i := (k • Scheme.Hom.id S.X.fibre).isHom
  rw [Scheme.Hom.nsmul_germ, Scheme.Hom.id_germ, Germ.comp_id] at i
  refine ⟨ψ, Law.isHom_of fun x y => Germ.comp_cancel u ?_, k, o, f, by rwa [← map_nsmul, smul_comm], Law.Pt.ext (by rw [Law.mul_comp, natCast_zsmul] at e; exact e.symm)⟩
  rw [i.sum]; simp only [← Germ.comp_assoc, e]; exact f.isHom.sum x y

theorem acts_ofM {x : M} (h : IsIntegral ℤ x) {χ} (l : S.X.Lifts S.X (.diagonal fun i => type {c} i.1 x) χ) : S.Acts (ofM x) (χ.map S.P.res) := by
  obtain ⟨f, a⟩ := S.X.exists_extends S.X (rightHom _ x) (Lat.mul_mem_order h)
  obtain rfl := l.unique a.log
  exact ⟨f.isHom.map _, 1, by simp, f.map _, by rw [one_smul, rep_ofM]; exact (Multiplies.of_iff omits_lams_prime).2 (addr_toTame a), (one_smul ..).symm⟩

theorem acts_one : S.Acts 1 .id := by simpa using S.acts_ofM isIntegral_one (χ := .id) (by simp [Model.Lifts])

theorem acts_π : S.Acts (algebraMap F D' S.π) (.pow S.q) := by simpa [φ_res] using S.acts_ofM S.isFrobenius.integral S.lifts

theorem acts_germ (f : (S.model L).fibre.Hom (S.model L').fibre) (h : Multiplies (S.rep δ) f.addr) : S.Acts δ f.germ := by
  have (L L' : Lat) : ∃ k : ℕ, k.Coprime ℓ ∧ ∃ f : (S.model L).fibre.Hom (S.model L').fibre, Multiplies (k : Alg D Scal) f.addr ∧ f.germ = S.law.mul k := by
    obtain ⟨k, o, l⟩ := L.exists_nsmul L'
    obtain ⟨f, a⟩ := (S.model L).exists_extends (S.model L') (rightHom _ k) fun a m => by simpa [Nat.cast_comm] using l a m
    refine ⟨k, o, f.map _, by simpa using (Multiplies.of_iff omits_lams_prime).2 (addr_toTame a), .trans ?_ (Law.map_mul ..).symm⟩
    exact congrArg (Abelian.Germ.map S.P.res) (((S.lifts_iff).1 a.log).unique (by convert S.X.lifts_mul k; ext; simp [Matrix.diagonal_apply]))
  obtain ⟨k, o, a, m, e⟩ := this .basic L
  obtain ⟨j, p, b, n, g⟩ := this L' .basic
  have i := f.isHom
  rw [S.fibre_law L, S.fibre_law L'] at i
  refine ⟨i, j * k, p.mul_left o, b.comp (f.comp a), ?_, Law.Pt.ext ?_⟩
  · rw [mul_smul, nsmul_eq_mul', nsmul_eq_mul]; exact (m.comp omits_lams_prime h).comp omits_lams_prime n
  · change b.germ.comp (f.germ.comp a.germ) = _
    rw [e, g, Law.mul_comp, mul_smul, natCast_zsmul]
    exact congr((j • $((i.pt.map_zsmul k ⟨.id⟩).trans (by rw [natCast_zsmul]; exact congrArg _ (Law.Pt.ext (Germ.comp_id _))))).germ)

namespace Acts
variable {S} {ψ ψ' : Germ Ix Ix S.P.Res}

theorem unique (a : S.Acts δ ψ) (b : S.Acts δ ψ') : ψ = ψ' := by
  obtain ⟨-, k, o, f, m, a⟩ := a
  obtain ⟨-, j, p, g, n, b⟩ := b
  have : j • f = k • g := Scheme.Hom.ext_addr fun _ => by
    rw [Scheme.Hom.nsmul_addr, Scheme.Hom.nsmul_addr, (multiplies_nsmul m j).unique (smul_comm k j (S.rep δ) ▸ multiplies_nsmul n k)]
  apply congrArg Scheme.Hom.pt at this
  rw [map_nsmul, map_nsmul, a, b, smul_comm, smul_smul, smul_smul] at this
  exact Germ.comp_cancel (S.law.isUnit_mul_nat (o.mul_left p)) (by simp only [Law.mul_comp, natCast_zsmul]; exact congrArg _ this)

protected theorem add (a : S.Acts δ ψ) (b : S.Acts δ' ψ') : S.Acts (δ + δ') (S.law.sum ψ ψ') := by
  obtain ⟨u, k, o, f, m, a⟩ := a
  obtain ⟨v, j, p, g, n, b⟩ := b
  refine ⟨Law.isHom_of fun x y => ?_, k * j, o.mul_left p, j • f + k • g, ?_, ?_⟩
  · simp only [Law.sum_comp, u.sum, v.sum]
    exact congr($(add_add_add_comm (G := S.law.Pt _) ⟨ψ.comp x⟩ ⟨ψ.comp y⟩ ⟨ψ'.comp x⟩ ⟨ψ'.comp y⟩).germ)
  · rw [map_add, smul_add, mul_nsmul, mul_smul, Scheme.Hom.add_addr, Scheme.Hom.nsmul_addr, Scheme.Hom.nsmul_addr]
    exact (multiplies_nsmul m j).add omits_lams_prime (multiplies_nsmul n k)
  · rw [map_add, map_nsmul, map_nsmul, a, b, ← mul_nsmul, smul_smul, ← smul_add]; rfl

protected theorem mul (a : S.Acts δ ψ) (b : S.Acts δ' ψ') : S.Acts (δ * δ') (ψ'.comp ψ) := by
  obtain ⟨u, k, o, f, m, a⟩ := a
  obtain ⟨v, j, p, g, n, b⟩ := b
  refine ⟨Law.isHom_of fun x y => by simp only [Germ.comp_assoc, u.sum, v.sum], k * j, o.mul_left p, g.comp f, ?_, ?_⟩
  · rw [map_mul, ← smul_mul_smul_comm]; exact m.comp omits_lams_prime n
  · change S.law.change f.germ (Scheme.Hom.pt g) = _
    rw [b, map_nsmul, mul_nsmul]; exact congrArg _ ((congrArg v.pt a).trans (map_nsmul ..))

theorem comm (a : S.Acts δ ψ) {d : D} (h : ∀ a ∈ Abelian.order, d * a ∈ Abelian.order) {o χ} (l : S.X.Lifts S.X (mulHom {c} d 1 o).mat χ) :
    ψ.comp (χ.map S.P.res) = (χ.map S.P.res).comp ψ := by
  obtain ⟨-, k, p, f, m, a⟩ := a
  obtain ⟨g, b⟩ := S.X.exists_extends S.X (mulHom {c} d 1 o) (by simpa)
  obtain rfl := l.unique b.log
  have : f.comp (g.map _) = (g.map _).comp f := Scheme.Hom.ext_addr <| toTame_surjective.forall.2 fun x => by
    obtain ⟨y, u, v⟩ := ((m x).and (m (d * x))).exists
    change f.addr (g.addr _) = g.addr (f.addr _)
    rw [addr_toTame b, u, addr_toTame b, mulHom_map, mulHom_map, mul_one, v, mul_one, mul_assoc]
  have e : f.germ = (S.law.mul k).comp ψ := by rw [Law.mul_comp, natCast_zsmul]; exact congr($(a).germ)
  refine Germ.comp_cancel (S.law.isUnit_mul_nat p) ?_
  rw [← Germ.comp_assoc, ← e, Law.mul_comp, natCast_zsmul]
  exact congr($(this).germ).trans congr($((congrArg (g.map S.P.res).isHom.pt a).trans (map_nsmul ..)).germ)

theorem coeff_pow (a : S.Acts δ ψ) (i d) : coeff d (ψ i) ^ S.q = coeff d (ψ i) := by
  have e := congr(coeff (S.q • d) ($((a.mul S.acts_π).unique (Algebra.commutes S.π δ ▸ S.acts_π.mul a)) i))
  rwa [Germ.comp_apply, Germ.comp_apply, Germ.pow_apply, map_pow, Germ.pull_X, Germ.pow_pull, ← map_iterateFrobenius_expand ℓ (NeZero.ne _), coeff_map,
    coeff_expand_smul] at e

end Acts
end Setup
end SteinbergForms.Deform
