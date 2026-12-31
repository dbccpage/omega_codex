import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.ShimuraTaniyama
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Height

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power
open NumberField Function Matrix Formal
open scoped Classical
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A B : Torus V ι} [A.Algebraic] {α : A.Power κ M} {φ : Qbar →+* Qbar} {P : QPlace} {Λ Λ' : Submodule ℤ V} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ]
  {X : Model A Λ P} {b : κ → V} {c c' : (M →+* Qbar) → ℕ → Qbar}

theorem hom_nsmul (h : Surjective (α.combine b)) (k : ℕ) (a : κ → V) :
    (α.hom h (k • a)).map = k • (α.hom h a).map ∧ (α.hom h (k • a)).mat = diagonal (fun _ => (k : Qbar)) * (α.hom h a).mat :=
  ⟨LinearMap.ext (h.forall.2 fun x => by rw [LinearMap.smul_apply, hom_combine, hom_combine]; simp [Finset.smul_sum]), by
    simpa [← mul_assoc] using! congr($(α.base_act (b := a) k) * (α.base b)⁻¹)⟩

theorem Frame.exists_multiple (h : α.Frame Λ P.p b) (x : κ → 𝓞 M) (t : κ → κ) :
    ∃ k : ℕ, k.Coprime P.p ∧ ∀ a ∈ Λ, k • (α.hom h.exists_eq fun l => α.act (x l) (b (t l))).map a ∈ Λ := by
  have s : Surjective (α.combine b) := h.exists_eq
  refine exists_common (Submodule.IsLattice.fg (A := ℚ) (M := Λ)) (α.hom s _).map.toAddMonoidHom _ (by simp) (fun _ _ => .mul_left)
    (s.forall.2 fun y m => mk_mem_tame.1 ?_)
  rw [LinearMap.toAddMonoidHom_coe, hom_combine, combine_apply, map_sum]
  refine sum_mem fun l _ => ?_
  simpa using h.act_mem (x := y l * x l)
    (((h.mem_iff y).1 (mk_mem_tame.2 ⟨1, by simp, by simpa using m⟩) l).imp fun n i => ⟨i.1, mul_assoc _ (y l) _ ▸ i.2.mul (x l).2⟩) (t l)

theorem Frame.exists_lifts (h : α.Frame Λ P.p b) (X : Model A Λ P) (x : κ → 𝓞 M) : ∃ χ, X.Lifts X (α.hom h.exists_eq fun l => α.act (x l) (b l)).mat χ := by
  have s : Surjective (α.combine b) := h.exists_eq
  obtain ⟨k, c, m⟩ := h.exists_multiple x id
  obtain ⟨ψ, e⟩ := X.exists_extends X (α.hom s (k • fun l => α.act (x l) (b l))) (by rw [(hom_nsmul ..).1]; exact m)
  have z : k ≠ 0 := by rintro rfl; simp [P.prime.ne_one] at c
  have l : X.Lifts X (diagonal fun _ => (k : Qbar)⁻¹) (X.law.mul k).inv := by
    have := congr((Germ.ofMatrix (diagonal fun _ : ι => (k : Qbar)⁻¹)).comp (($(X.lifts_mul k)).comp ((X.law.mul k).inv.map P.ring.subtype)))
    rw [Germ.comp_assoc, ← Germ.map_comp, Germ.comp_inv (X.isUnit_mul c)] at this
    simpa [← Germ.comp_assoc, Germ.ofMatrix_comp, z, Model.Lifts] using this.symm
  have := l.comp e.log
  rw [(hom_nsmul ..).2, ← mul_assoc] at this
  exact ⟨_, by simpa [z] using! this⟩

theorem Normal.lifts_base (n : α.Normal φ X b c) {a U ψ} (e : α.base a = α.base b * U) :
    X.Lifts X (α.base a * (α.base b)⁻¹) ψ ↔ (α.normalLog φ P c).comp (ψ.map P.ring.subtype) = (Germ.ofMatrix U).comp (α.normalLog φ P c) :=
  n.lifts_iff n ((nonsing_inv_mul_cancel_right _ _ (n.isUnit.1.map detMonoidHom)).trans e)

theorem Normal.lifts_swap (n : α.Normal φ X b c) {t : κ → κ} (h : Involutive t) :
    X.Lifts X (α.base (fun k => b (t k)) * (α.base b)⁻¹) (.proj fun i => α.idx i (t (α.col i))) := by
  have v : Involutive fun i => α.idx i (t (α.col i)) := fun i => by simp [h _]
  refine (n.lifts_base (U := .of fun i j => if α.idx i (t (α.col i)) = j then 1 else 0) ?_).2 (Germ.ext fun i => ?_)
  · ext i j; simp [Matrix.mul_apply, v.eq_iff, base]
  · simp only [Germ.ofMatrix_comp_apply]
    simp only [Germ.comp_apply, of_apply, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq, Germ.map_proj, normalLog_apply, series, map_sum]
    exact Fintype.sum_bijective _ v.bijective _ _ fun k => by rw [Germ.pull_typical (Germ.proj_apply ..), Germ.axis_typical]; simp [h.injective.eq_iff]

variable (s : P.Separates M) (f : P.Frobenius 1 φ) (cj : ∀ σ : M →+* Qbar, φ.comp σ = σ.comp (IsCMField.complexConj M : M →+* M))
include cj

theorem turn_two (σ : M →+* Qbar) : turn φ 2 σ = σ := by ext; simp [turn_succ, cj]

theorem turn_parity (i j) : j % 2 = 0 ∧ turn φ j (α.type i) = α.type i ∨ j % 2 = 1 ∧ turn φ j (α.type i) ∉ Set.range α.type := by
  rw [← show turn φ (j % 2) (α.type i) = turn φ j _ from IsPeriodicPt.iterate_mod_apply (turn_two cj _) j]
  refine j.mod_two_eq_zero_or_one.imp (fun e => by simp [e]) fun e => ⟨e, ?_⟩
  rw [e, turn_one, cj, α.conj_mem]; simp

theorem type_eq_of_turn {i k j} (h : turn φ j (α.type k) = α.type i) : α.type k = α.type i :=
  ((α.turn_parity cj k j).resolve_right fun n => n.2 ⟨i, h.symm⟩).2.symm.trans h

theorem single_closed (l i k j) (a : α.col k = α.col i) (h : turn φ j (α.type k) = α.type i) : k ∈ ({l} : Set ι) ↔ i ∈ ({l} : Set ι) := by
  rw [α.index_eq_iff.2 ⟨type_eq_of_turn cj h, a⟩]

theorem Normal.splits (n : α.Normal φ X b c) : (X.law.map P.res).Splits := fun i => by
  refine Germ.map_keep P.res {i} ▸ (Model.Lifts.isHom ((n.lifts_iff n (U := diagonal fun k => if k = i then 1 else 0)
    (nonsing_inv_mul_cancel_right _ _ (n.isUnit.1.map detMonoidHom))).2 ?_)).map P.res
  rw [Germ.map_keep, α.normalLog_keep (single_closed cj i)]; congr 1; ext1; simp [Germ.keep_apply, Germ.ofMatrix_diagonal]

theorem Normal.isDiag (n : α.Normal φ X b c) {χ : Germ ι ι P.ring} {a}
    (e : (α.normalLog φ P c).comp (χ.map P.ring.subtype) = (Germ.ofMatrix (diagonal a)).comp (α.normalLog φ P c)) : (χ.map P.res).IsDiag := fun i => by
  have : χ.comp (.keep {i}) = (Germ.keep {i}).comp χ := Germ.map_injective P.ring.subtype_injective (by simpa using n.comp_keep (single_closed cj i) e)
  simpa using congrArg (Germ.map P.res) this

include s f

theorem Normal.height (n : α.Normal φ X b c) (fr : α.Frame Λ P.p b) {x χ} (l : X.Lifts X (diagonal (α.type · x)) χ) :
    (χ.map P.res).IsDiag ∧ ∀ i m, P.v (α.type i x) = P.v P.p ^ m → Associated (.X () ^ P.p ^ (2 * m)) ((χ.map P.res).entry i i ()) := by
  have d := n.isDiag cj ((n.lifts_iff n ((α.base_act x).symm.trans (α.base_mul fun _ => x))).1 l)
  refine ⟨d, fun i m v => ?_⟩
  let H := Host.mk Λ b fr X
  have t := n.top fr s f i
  have e := n.coeffs_axis i
  generalize (fun j => c (α.type i) j * P.p ^ α.steps φ (α.type i) j) = β at t e
  have z : x ≠ 0 := by rintro rfl; simpa [P.prime.ne_zero] using v.symm
  have st : α.steps φ (α.type i) (2 * m) = m := by
    rw [α.steps_mul (turn_two cj _), α.steps_add φ 1 1, turn_one, cj, steps_conj, one_mul]
  have a q : .X () ^ (P.p ^ (2 * m) * q) ∣ (χ.map P.res).entry i i () ↔ (fun j => β (j + 2 * m)) ∈ α.good φ P (α.type i) q := by
    have g := good_shift_iff (n := q) t.mem (2 * m)
    rw [turn_mul (turn_two cj _), st] at g
    refine .trans (b := (fun j => turn φ j (α.type i) x * β j) ∈ α.good φ P (α.type i) (P.p ^ (2 * m) * q)) ?_ (.trans ⟨fun g => ?_, fun g => ?_⟩ g)
    · have w : α.curve φ P (α.type i) (b (α.col i)) (fun j => turn φ j (α.type i) x * β j) = X.coeffs ⟨χ.comp (.axis i)⟩ := by
        rw [l.coeffs ⟨_⟩, e, curve_eq_mul (β := β) (μ := fun i _ => α.type i x) (by simp +contextual)]; simp [diagonal, Pi.mul_def]
      rw [H.mem_good (α.col i), w, Model.curves, AddSubgroup.mem_map_iff_mem Model.coeffs_injective, ← mem_deep_iff_dvd]
      show _ ↔ ∀ j, (χ.comp (.axis i)).map P.res j ∈ deep _ _ _
      rw [Germ.map_comp, show (Germ.axis i).map P.res = .axis i by simp [Germ.axis], d.comp_axis]
      simp [Germ.axis_comp, -Germ.comp_apply, ite_mem]
    · simpa [← mul_assoc, z] using good_act f g (x := P.p ^ m / x) (by simp [v, div_self_le_one])
    · simpa [← mul_assoc, P.prime.ne_zero] using good_act f g (x := x / P.p ^ m) (by simp [v, div_self_le_one])
  have u := H.top_shift s f t (turn_mul (turn_two cj _) m)
  obtain ⟨y, -, w⟩ := (H.mem_good (α.col i)).1 u.mem
  have one := (a 1).2 ((H.mem_good (α.col i)).2 (w ▸ H.X.coeffs_mem y))
  have two := mt (a 2).1 ((H.top_iff s f u.mem).1 u)
  obtain ⟨k, h⟩ := Germ.exists_associated (u := (χ.map P.res).entry i i ()) fun z => two (z ▸ dvd_zero _)
  obtain ⟨k, -, rfl, -⟩ := (l.isHom.map P.res).height P.p (n.splits cj) d h
  rw [← h.dvd_iff_dvd_right, Formal.pow_dvd_iff] at one two
  rwa [show 2 * m = k from ((Nat.pow_le_pow_iff_right P.prime.one_lt).1 (by simpa using one)).antisymm
    (not_lt.1 fun g => two ((Nat.mul_le_mul_left _ P.prime.two_le).trans (Nat.pow_le_pow_right P.prime.pos g)))]

theorem type_eq_of_below {i k} (h : P.below (α.type k) = P.below (α.type i)) : α.type k = α.type i := (s.exists_turn f h).elim fun _ => type_eq_of_turn cj

theorem exists_valuations (m : (M →+* Qbar) → ℕ) : ∃ x : 𝓞 M, ∀ i, P.v (α.type i x) = P.v P.p ^ m (α.type i) := by
  choose e h using fun σ : Set.range α.type => Ideal.exists_forall_sub_mem_ideal (I := fun τ : Set.range α.type => (P.below τ.1).asIdeal) (by
    rintro ⟨_, i, rfl⟩ ⟨_, k, rfl⟩ n
    exact Ideal.isCoprime_of_isMaximal fun e => n (Subtype.ext (type_eq_of_below s f cj (IsDedekindDomain.HeightOneSpectrum.ext e)))) (Pi.single σ 1)
  simp only [QPlace.mem_below] at h
  have one (σ : Set.range α.type) : P.v (σ.1 (e σ)) = 1 := by simpa using P.v.map_one_add_of_lt (h σ σ)
  obtain ⟨N, l⟩ := (Filter.eventually_all.2 fun σ : Set.range α.type => Filter.eventually_all.2 fun τ => Filter.eventually_all.2 fun n : τ ≠ σ =>
    (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := P.v (σ.1 (e τ))) (by simpa [n] using h τ σ)).eventually_lt_const (pow_pos P.v_p_pos (m σ))).exists
  suffices ∀ σ : Set.range α.type, P.v (∑ τ : Set.range α.type, P.p ^ m τ * σ.1 (e τ) ^ N) = P.v P.p ^ m σ from
    ⟨∑ τ : Set.range α.type, P.p ^ m τ * e τ ^ N, fun i => by simpa using this ⟨_, i, rfl⟩⟩
  refine fun σ => (P.v.map_sum_eq_of_lt (Finset.mem_univ σ) fun τ n => ?_).trans (by simp [one])
  simpa [one] using (mul_le_of_le_one_left' (pow_le_one₀ (n := m τ) zero_le P.v_lt.le)).trans_lt (l σ τ (by simpa using n))

omit f in
theorem Normal.diagonal (n : α.Normal φ X b c) {x : κ → 𝓞 M} {χ} (l : X.Lifts X (α.base (fun k => α.act (x k) (b k)) * (α.base b)⁻¹) χ) :
    (χ.map P.res).IsDiag ∧ ∀ i, jacobian χ i i = s.emb (α.type i) (x (α.col i)) := by
  have e := (n.lifts_base (α.base_mul _)).1 l
  have j : jacobian (α.normalLog φ P c) = Matrix.diagonal fun i => c (α.type i) 0 := by
    ext i k
    simpa [Germ.jacobian_apply, sub_eq_zero, MvPowerSeries.coeff_index_single_X, Matrix.diagonal, eq_comm (a := k)] using
      (mem_deep_two.1 (deep_anti P.prime.two_le (α.normalLog_sub_mem (φ := φ) (c := c) i))).2 k
  have : jacobian (χ.map P.ring.subtype) = Matrix.diagonal fun i => α.type i (x (α.col i)) :=
    n.isUnit.2.mul_left_cancel (by rw [← Germ.jacobian_comp, e]; simp [j, mul_comm])
  exact ⟨n.isDiag cj e, fun i => Subtype.ext (by simpa using congr($this i i))⟩

omit s f cj

theorem lifts_nsmul (h : Surjective (α.combine b)) {a χ} (l : X.Lifts X (α.base a * (α.base b)⁻¹) χ) (k : ℕ) :
    X.Lifts X (α.hom h (k • a)).mat ((X.law.mul k).comp χ) := by
  rw [(hom_nsmul ..).2, hom_mat]; exact (X.lifts_mul k).comp l

theorem comm_of_mul {R : Type} [CommRing R] {G G' : Law ι R} {ψ χ χ' : Germ ι ι R} (h : G.IsHom G' ψ) {k} (u : IsUnit (jacobian (G'.mul k)))
    (e : ψ.comp ((G.mul k).comp χ) = ((G'.mul k).comp χ').comp ψ) : ψ.comp χ = χ'.comp ψ := Germ.comp_cancel u <| by
  rw [← Germ.comp_assoc _ _ ψ, ← e, Law.mul_comp, Law.mul_comp]
  rw [← h.pt_apply_germ (k • _), map_zsmul, show h.pt ⟨χ⟩ = ⟨ψ.comp χ⟩ from Law.Pt.ext (by simp)]

section
variable [B.Algebraic] {β : B.Power κ M} {Y : Model B Λ' P} {ψ : Germ ι ι P.Res} (ea : β.act = α.act) (fx : α.Frame Λ P.p b) (fy : β.Frame Λ' P.p b)

variable (α β X Y b ψ) in
def Intertwines : Prop := ∀ (x : κ → 𝓞 M) (t : κ → κ) ⦃a χ χ'⦄, (fun l => α.act (x l) (b (t l))) = a → X.Lifts X (α.base a * (α.base b)⁻¹) χ →
  Y.Lifts Y (β.base a * (β.base b)⁻¹) χ' → ψ.comp (χ.map P.res) = (χ'.map P.res).comp ψ

include ea fx fy

theorem intertwines (hom : (X.law.map P.res).IsHom (Y.law.map P.res) ψ)
    (comm : ∀ (u : A.Hom A) (w : B.Hom B), u.map = w.map → (∀ x, Commute (α.act x) u.map) → (∀ a ∈ Λ, u.map a ∈ Λ) → (∀ a ∈ Λ', u.map a ∈ Λ') →
    ∀ χ χ', X.Lifts X u.mat χ → Y.Lifts Y w.mat χ' → ψ.comp (χ.map P.res) = (χ'.map P.res).comp ψ) : α.Intertwines X b β Y ψ := by
  intro x t a χ χ' e l l'
  have sx : Surjective (α.combine b) := fx.exists_eq
  have sy : Surjective (β.combine b) := fy.exists_eq
  have same a : (α.hom sx a).map = (β.hom sy a).map := LinearMap.ext <| sx.forall.2 fun x => by
    have e a : α.combine a x = β.combine a x := by simp [ea]
    rw [hom_combine, e, e, hom_combine]
  obtain ⟨k, c, m⟩ := fx.exists_multiple x t
  obtain ⟨k', c', m'⟩ := fy.exists_multiple x t
  simp only [ea, e] at m m'
  have := comm (α.hom sx ((k * k') • a)) (β.hom sy ((k * k') • a)) (same _) (α.hom_commute sx _)
    (fun v h => by rw [(hom_nsmul ..).1, LinearMap.smul_apply, mul_nsmul]; exact nsmul_mem (m v h) _)
    (fun v h => by rw [same, (hom_nsmul ..).1, LinearMap.smul_apply, mul_nsmul']; exact nsmul_mem (m' v h) _) _ _ (lifts_nsmul sx l _) (lifts_nsmul sy l' _)
  simp only [Germ.map_comp, ← Law.map_mul] at this
  exact comm_of_mul hom (by rw [Law.map_mul, Germ.jacobian_map]; exact (Y.isUnit_mul (c.mul_left c')).map P.res.mapMatrix) this

include s cj in
theorem Intertwines.character (comm : α.Intertwines X b β Y ψ) (ec : β.col = α.col) (nx : α.Normal φ X b c) (ny : β.Normal φ Y b c') {i j n}
    (h : Associated (.X () ^ n) (ψ.entry j i ())) (x : κ → 𝓞 M) : P.res (s.emb (α.type i) (x (α.col i))) ^ n = P.res (s.emb (β.type j) (x (α.col j))) := by
  obtain ⟨χ, l⟩ := fx.exists_lifts X x
  obtain ⟨χ', l'⟩ := fy.exists_lifts Y x
  have a := nx.diagonal s cj (x := x) l
  have a' := ny.diagonal s cj (x := x) l'
  have e := congr(($(comm x id rfl l (by rw [← ea]; exact l'))).entry j i)
  rw [a.1.entry_comp, a'.1.comp_entry] at e
  simpa [Germ.jacobian_entry, a.2, a'.2, ec] using Germ.pow_eq_of_comp h e

include s f cj in
theorem Intertwines.exists_heights (comm : α.Intertwines X b β Y ψ) (ec : β.col = α.col) (et : ∀ i, β.type i = α.type i ∨ β.type i = φ.comp (α.type i))
    (nx : α.Normal φ X b c) (ny : β.Normal φ Y b c') (hom : (X.law.map P.res).IsHom (Y.law.map P.res) ψ) (ne : ∀ i, ψ i ≠ 0) :
    ψ.IsDiag ∧ ∃ e : (M →+* Qbar) → ℕ, ∀ i, Associated (.X () ^ P.p ^ e (α.type i)) (ψ.entry i i ()) := by
  have ch {i j n} := comm.character s cj ea fx fy ec nx ny (i := i) (j := j) (n := n)
  have bel j : P.below (β.type j) = P.below (α.type j) := by ext; obtain e | e := et j <;> simp [QPlace.mem_below, e, f.v_eq]
  have d : ψ.IsDiag := hom.isDiag (nx.splits cj) (ny.splits cj) fun j i n => by
    by_contra z
    obtain ⟨m, h⟩ := Germ.exists_associated z
    have z : m ≠ 0 := by simpa using ch h 0
    refine n (α.index_eq_iff.2 ⟨type_eq_of_below s f cj ?_, by_contra fun e => by simpa [e] using ch h (Pi.single (α.col i) 1)⟩)
    ext x; simp only [← bel j, QPlace.mem_below, ← s.coe_emb, ← P.res_eq_zero, ← ch h fun _ => x, pow_eq_zero_iff z]
  have a i : ∃ e, Associated (.X () ^ P.p ^ e) (ψ.entry i i ()) := by
    obtain ⟨m, h⟩ := Germ.exists_associated (u := ψ.entry i i ()) fun z => ne i (by simpa [z] using congr($(d.proj_comp i) ()))
    obtain ⟨e, -, rfl, -⟩ := hom.height P.p (nx.splits cj) d h
    exact ⟨e, h⟩
  choose e a using a
  obtain ⟨e, rfl⟩ := (factorsThrough_iff (f := α.type) e).1 fun i j t => by
    have w := comm 1 (Equiv.swap (α.col i) (α.col j)) (by simp) (nx.lifts_swap (Equiv.swap_apply_self (α.col i) (α.col j))) (ny.lifts_swap (Equiv.swap_apply_self _ _))
    have x i k : β.idx i k = α.idx i k := (α.idx_eq_iff.2 ⟨type_eq_of_below s f cj (by simp [← bel]), by simp [← ec]⟩).symm
    have : ψ.entry i i = ψ.entry j j := by
      have q : (Germ.proj fun _ : Unit => i).comp (.proj fun k => α.idx k (Equiv.swap (α.col i) (α.col j) (α.col k))) = .proj (R := P.Res) fun _ => j := by
        ext1; simp [α.idx_eq_iff.2 ⟨t.symm, rfl⟩]
      simp only [x, ec, Germ.map_proj] at w
      have := congr((Germ.proj fun _ : Unit => i).comp $w)
      rw [← Germ.comp_assoc, ← Germ.comp_assoc, q, d.proj_comp, d.proj_comp, Germ.comp_assoc, q] at this
      simpa [Germ.comp_assoc] using congr(($this).comp (.axis j))
    have := ((this ▸ a i).trans (a j).symm).dvd_dvd
    simpa only [Formal.pow_dvd_iff, Nat.pow_le_pow_iff_right P.prime.one_lt, le_antisymm_iff] using this
  exact ⟨d, e, a⟩

end

variable (α) in
theorem exists_inert [B.Algebraic] (β : B.Power κ M) (ea : β.act = α.act) (ec : β.col = α.col) (s : P.Separates M) (f : P.Frobenius 1 φ)
    (cj : ∀ σ : M →+* Qbar, φ.comp σ = σ.comp (IsCMField.complexConj M : M →+* M)) (et : ∀ i, β.type i = α.type i ∨ β.type i = φ.comp (α.type i))
    (fx : α.Frame Λ P.p b) (fy : β.Frame Λ' P.p b) {X : Model A Λ P} {Y : Model B Λ' P} (nx : α.Normal φ X b c) (ny : β.Normal φ Y b c')
    {ψ : Germ ι ι P.Res} (hom : (X.law.map P.res).IsHom (Y.law.map P.res) ψ) (ne : ∀ i, ψ i ≠ 0)
    (comm : ∀ (u : A.Hom A) (w : B.Hom B), u.map = w.map → (∀ x, Commute (α.act x) u.map) → (∀ a ∈ Λ, u.map a ∈ Λ) → (∀ a ∈ Λ', u.map a ∈ Λ') →
      ∀ χ χ', X.Lifts X u.mat χ → Y.Lifts Y w.mat χ' → ψ.comp (χ.map P.res) = (χ'.map P.res).comp ψ) :
    ∃ (x : M) (k : ℕ) (χ : Germ ι ι P.ring) (ψ' : Germ ι ι P.Res), x ≠ 0 ∧ (∀ a ∈ Λ, α.act x a ∈ Λ) ∧ X.Lifts X (.diagonal fun i => α.type i x) χ ∧
      ψ.comp (χ.map P.res) = ψ'.comp ((X.law.map P.res).mul (P.p ^ k)) ∧
      ∀ i, Associated (.X i ^ if β.type i = α.type i then 1 else P.p) (ψ' i) := by
  obtain ⟨d, e, a⟩ := (intertwines ea fx fy hom comm).exists_heights s f cj ea fx fy ec et nx ny hom ne
  obtain ⟨k, le⟩ := Finite.exists_le e
  obtain ⟨x, v⟩ := α.exists_valuations s f cj fun σ => k - e σ / 2
  obtain ⟨r, cp, m⟩ := fx.exists_conductor
  obtain ⟨χ, ⟨-, l, -⟩⟩ := X.exists_extends X (α.scalar _) (m x)
  replace v i : P.v (α.type i (r * x)) = _ := .trans (by simp [P.v_natCast_eq.2 cp]) (v i)
  obtain ⟨dχ, hχ⟩ := nx.height s f cj fx l
  obtain ⟨dp, hp⟩ := nx.height s f cj fx (x := P.p ^ k) (χ := X.law.mul (P.p ^ k : ℕ)) (by simpa using X.lifts_mul (P.p ^ k))
  have w i : ∃ w : Germ Unit Unit P.Res, (ψ.comp (χ.germ.map P.res)).entry i i = w.comp (((X.law.mul (P.p ^ k : ℕ)).map P.res).entry i i) ∧
      Associated (.X () ^ P.p ^ (e (α.type i) % 2)) (w ()) := by
    obtain ⟨n, u, en, -, au, eu⟩ := Law.IsHom.height P.p (ψ := ψ.comp (χ.germ.map P.res)) (G' := Y.law.map P.res) (Law.isHom_of fun _ _ => by
      simp only [Germ.comp_assoc, ((Model.Lifts.isHom l).map P.res).sum, hom.sum]) (nx.splits cj) (d.comp dχ)
      (i := i) (n := P.p ^ (2 * (k - e (α.type i) / 2)) * P.p ^ e (α.type i)) (by rw [dχ.entry_comp]; exact Germ.associated_comp (a i) (hχ i _ (v i)))
    obtain ⟨n', w, en', j, aw, ew⟩ := ((X.lifts_mul _).isHom.map P.res).height P.p (nx.splits cj) dp (hp i k (by simp))
    simp only [← pow_add, Nat.pow_right_inj P.prime.one_lt] at en en'
    refine ⟨u.comp ((Germ.pow (P.p ^ (e (α.type i) % 2))).comp w.inv), ?_, ?_⟩
    · rw [eu, ew, Germ.comp_assoc, Germ.comp_assoc, ← Germ.comp_assoc w.inv, Germ.inv_comp j, Germ.id_comp, Germ.pow_comp_pow]
      congr 2; rw [← pow_add]; congr 1; have := le (α.type i); omega
    · have := aw.map w.inv.pull
      rw [← Germ.comp_apply w, Germ.comp_inv j] at this
      exact .trans (by simpa using this.symm.pow_pow) (au.map (Germ.pull _))
  choose w ew aw using w
  refine ⟨_, k, _, ⟨fun i => (w i).comp (.proj fun _ => i) (), by simp⟩, fun z => ?_, m x, l, Germ.ext fun i => ?_, fun i => ?_⟩
  · simpa [z, P.prime.ne_zero] using (v α.nonempty.some).symm
  · have := (d.comp dχ).proj_comp i
    rw [ew, Germ.comp_assoc, ← dp.proj_comp] at this
    simpa [Germ.comp_pull] using congr($this ())
  · refine .trans (.of_eq ?_) ((aw i).map (Germ.proj fun _ => i).pull)
    have t : turn φ (e (α.type i)) (α.type i) = β.type i := (s.turn_eq_iff f).2 fun x =>
      (intertwines ea fx fy hom comm).character s cj ea fx fy ec nx ny (a i) fun _ => x
    obtain ⟨p, q⟩ | ⟨p, q⟩ := α.turn_parity cj i (e (α.type i)) <;> rw [t] at q
    exacts [by simp [p, q], by simp [p, show β.type i ≠ α.type i from fun z => q ⟨i, z.symm⟩]]

end SteinbergForms.Abelian.Torus.Power
