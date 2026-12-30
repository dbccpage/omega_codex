import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.JointPresentationBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Statement
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.ProductFrames
import Gln.GaussianModel.QuaternionForms.Rings.Action.CommutingActions

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Set
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts)
open Grand.Variety (ev od)
open Grand
open scoped ENNReal NNReal
variable {R Λ ι : Type} [Sections R] [Ring Λ] {k l l' j : ℕ} {G G' : Gauge Λ}

private theorem lies_image {α : Type} {T} [MulAction Laurent.Sym α] {x : α} (g : Laurent.Sym) : Lies T x → Lies (g '' T) (g • x) := fun ⟨S, l, c, h⟩ => ⟨g '' S, Set.image_mono l, c.image _, fun k e => by
  simpa [mul_smul, inv_smul_eq_iff] using h (g⁻¹ * k * g) fun s m => by simp [e _ ⟨s, m, rfl⟩]⟩

theorem Slow.swap_units {E E' : Fin j → Fin j → R} (h : Hall.IsUnits E) (k : Hall.IsUnits E') (comm : ∀ a b c d, Commute (E' a b) (E c d)) :
    letI w := ∑ a, ∑ b, E a b * E' b a; w * w = 1 ∧ ∀ a b, w * E' a b = E a b * w := by
  refine ⟨?_, fun a b => ?_⟩
  · simp only [Finset.sum_mul, Finset.mul_sum, (comm ..).mul_mul_mul_comm, h.mul, k.mul]
    simp [← Finset.sum_mul, ← Finset.mul_sum, h.sum, k.sum]
  · simp only [Finset.sum_mul, mul_assoc, k.mul]; simp [Finset.mul_sum, ← mul_assoc, h.mul]

theorem Chart.exists_unit [Countable ι] {α : Type} [Countable α] (C : Chart R j) (x : α → R) {y : ι → R} (comm : ∀ i a b, Commute (C.E a b) (y i)) :
    ∃ (κ : (consts R)ˣ) (g : ι → Sym), (∀ a b, κ.1.1 * od (C.E a b) = C.E a b * κ) ∧ (∀ i, Commute κ.1.1 (shared (x i))) ∧ ∀ i, κ.1.1 * shared (g i • y i) = y i * κ := by
  let J := ((even.trans even).trans odd).trans even
  have eq (s : R) : shared s = QuaternionForms.move J s := by simp only [J, ← QuaternionForms.Act.move_move]; rfl
  obtain ⟨A, inside, cA, lx⟩ := (lies_pi.2 fun i => QuaternionForms.lies_move J (OpField.lies (x i))).exists_countable
  obtain ⟨u, all⟩ := (((countable_range y).union (countable_range C.E.uncurry)).insert 0).exists_eq_range (insert_nonempty ..)
  obtain ⟨B, -, cB, lu⟩ := (lies_pi.2 fun i => OpField.lies (u i)).exists_countable
  obtain ⟨γ, still, into⟩ := Models.exists_into (S := range J) cA cB fun h => not_countable_univ (preimage_range J ▸ h.preimage J.injective)
  obtain ⟨θ, both⟩ := Layer.exists_swap_const γ (Sum.elim u (shared <| x ·))
  have conj : ∀ s ∈ range u, θ.1.1 * s = γ • s * θ := forall_mem_range.2 (both <| .inl ·)
  have on : ∀ s ∈ range u, Lies (range J) (γ • s) := forall_mem_range.2 fun i =>
    (lies_image γ (lu.apply i)).mono (image_subset_iff.2 fun s m => (em (s ∈ A)).elim (fun k => mem_of_eq_of_mem (s := range J) (still s k) (image_subset_range _ _ (inside k))) (into s m))
  have mE (a b) : C.E a b ∈ range u := all.le (.inr (.inr ⟨(a, b), rfl⟩))
  have my (i) : y i ∈ range u := all.le (.inr (.inl ⟨i, rfl⟩))
  have fresh {s : R} (l : Lies (range J) s) (z) : Commute (od z) s :=
    ((Grand.Variety.lies_range_odd_oddEmbedding z).apart l (Grand.Variety.disjoint_halves.symm.mono_right (range_comp_subset_range _ even))).commute
  obtain ⟨square, swap⟩ := Slow.swap_units (C.units.map (MulSemiringAction.toRingHom Sym R γ)) (C.units.map od) fun _ _ a b => fresh (on _ (mE a b)) _
  have const (a b) : γ • C.E a b ∈ consts R := mem_of_eq_of_mem ((Units.eq_mul_inv_iff_mul_eq (θ.map (consts R).subtype.toMonoidHom)).2 (conj _ (mE a b)).symm)
    (mul_mem (mul_mem θ.1.2 (C.const a b).1) θ⁻¹.1.2)
  let w : consts R := ⟨∑ a, ∑ b, γ • C.E a b * od (C.E b a), sum_mem fun a _ => sum_mem fun b _ => mul_mem (const a b) (Layer.moveConsts odd ⟨_, (C.const b a).1⟩).2⟩
  have keep {s : R} (l : Lies (range J) s) (h : ∀ a b, Commute (γ • C.E a b) s) : Commute w.1 s :=
    .sum_left .univ _ _ fun a _ => .sum_left .univ _ _ fun b _ => (h a b).mul_left (fresh l (C.E b a))
  have back {s t : R} (h : SemiconjBy θ.1.1 s t) : SemiconjBy θ⁻¹.1.1 t s := SemiconjBy.units_inv_symm_left (a := θ.map (consts R).subtype.toMonoidHom) h
  have copy (i) : ∃ g : Sym, shared (g • y i) = γ • y i := by
    obtain ⟨W, sub, count, l⟩ := (on _ (my i)).exists_countable
    obtain ⟨g, e⟩ := Site.exists_extend (count.preimage J.injective) J.injective.injOn
    exact ⟨g⁻¹ * γ, by rw [eq, mul_smul, QuaternionForms.move_eq J ((lies_image g⁻¹ l).mono (image_subset_iff.2 fun s m => by obtain ⟨s, rfl⟩ := sub m; rw [← e s m]; simpa)) e, smul_inv_smul]⟩
  choose g copy using copy
  let v : (consts R)ˣ := ⟨w, w, Subtype.ext square, Subtype.ext square⟩
  refine ⟨θ⁻¹ * v, g, fun a b => (back (conj _ (mE a b))).mul_left (swap a b), fun i => ?_,
    fun i => copy i ▸ (back (conj _ (my i))).mul_left (keep (on _ (my i)) fun a b => (comm i a b).map (MulSemiringAction.toRingHom Sym R γ))⟩
  have same : γ • shared (x i) = shared (x i) := eq (x i) ▸ (lx.apply i).elim fun _ h => h.2.2 γ fun s m => still s (h.1 m)
  exact (back ((both (.inr i)).trans (congrArg (· * _) same))).mul_left (keep (eq (x i) ▸ (lx.apply i).mono (inside.trans (image_subset_range ..))) fun a b =>
    same ▸ (aside_shared (C.const a b).2 (x i)).map (MulSemiringAction.toRingHom Sym R γ))

namespace Ambient
variable (A : Ambient R Λ) (κ : (consts R)ˣ) {U : Submodule Λ A.V} {x y : R}

def turn : Submodule Λ A.V ≃o Submodule Λ A.V := Submodule.orderIsoMapComapOfBijective (A.act κ) ((Module.End.isUnit_iff _).1 (κ.isUnit.map (A.act.comp (consts R).subtype)))

variable {A κ}

@[simp] theorem len_turn (U W) : G (A.turn κ U) (A.turn κ W) = G U W := G.map_eq ((Module.End.isUnit_iff _).1 (κ.isUnit.map (A.act.comp (consts R).subtype))).1 ..

theorem mem_turn {ξ} : ξ ∈ A.turn κ U ↔ A.act κ⁻¹.1 ξ ∈ U :=
  ⟨by rintro ⟨ξ, m, rfl⟩; rwa [A.act_mul, ← Subring.coe_mul, κ.inv_mul, Subring.coe_one, map_one], fun m => ⟨_, m, by rw [A.act_mul, ← Subring.coe_mul, κ.mul_inv]; simp⟩⟩

theorem turn_eq (h : ∀ c : consts R, A.Holds U c) : A.turn κ U = U := le_antisymm (Submodule.map_le_iff_le_comap.2 (h κ)) fun ξ m => mem_turn.2 (h _ ξ m)

theorem turn_im (h : κ.1.1 * x = y * κ) (U) : A.turn κ (A.im x U) = A.im y (A.turn κ U) := (A.im_mul ..).symm.trans ((congrArg (A.im · U) h).trans (A.im_mul ..))

theorem turn_comap (h : κ.1.1 * x = y * κ) (U : Submodule Λ A.V) : A.turn κ (U.comap (A.act x)) = (A.turn κ U).comap (A.act y) := by
  have : κ⁻¹.1.1 * y = x * κ⁻¹.1 := SemiconjBy.units_inv_symm_left (a := κ.map (consts R).subtype.toMonoidHom) h
  ext; simp only [mem_turn, Submodule.mem_comap, A.act_mul, this]
end Ambient

theorem Scheme.lift_turn (X : Scheme R k l) {A : Ambient R Λ} {κ : (consts R)ˣ} {t} (h : ∀ i : Option _, Commute κ.1.1 (shared (i.elim (X.lifts t).σ (X.lifts t).p))) (π c) (Z : ℚ → _) :
    X.lift A π c (A.turn κ <| Z ·) t = X.lift A π (c * κ) Z t := by
  have k (i) : Commute κ⁻¹.1.1 _ := Commute.units_inv_left (u := κ.map (consts R).subtype.toMonoidHom) (h i)
  have row {u : R} (h : ∀ i : Option _, Commute u (shared (i.elim (X.lifts t).σ (X.lifts t).p))) (ξ : _ → A.V) :
      A.row (fun i => shared ((X.lifts t).p i)) (A.act u <| ξ ·) = A.act u (A.row (fun i => shared ((X.lifts t).p i)) ξ) := by
    simp only [A.row_apply, map_sum, A.act_mul]; exact Finset.sum_congr rfl fun i _ => congrArg (A.act · _) (h (some i)).eq.symm
  have val (ξ : _ → A.V) : A.row (fun i => π (X.ω - 2 * X.w) t (od ((X.lifts t).q i)) * (c * κ)) ((A.act (shared (X.lifts t).σ)).compLeft _ ξ) =
      A.row (fun i => π (X.ω - 2 * X.w) t (od ((X.lifts t).q i)) * c) ((A.act (shared (X.lifts t).σ)).compLeft _ (A.act κ <| ξ ·)) := by
    simp only [A.row_apply, LinearMap.compLeft_apply, Function.comp_apply, A.act_mul, mul_assoc, show κ.1.1 * shared (X.lifts t).σ = _ from h none]; rfl
  apply le_antisymm <;> rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
  · refine ⟨_, ⟨(A.act κ⁻¹.1 <| ξ ·), ⟨fun i j => A.holds κ⁻¹.1.2 _ _ (m.1 i j), Submodule.mem_comap.2 (row k ξ ▸ A.mem_turn.1 m.2)⟩, rfl⟩, (val _).trans ?_⟩
    simp only [A.act_mul, ← Subring.coe_mul, κ.mul_inv, Subring.coe_one, map_one]; rfl
  exact ⟨_, ⟨_, ⟨fun i j => A.holds κ.1.2 _ _ (m.1 i j), _, m.2, (row h ξ).symm⟩, rfl⟩, (val ξ).symm⟩

open GaussianFoundations.Galois
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {X : Scheme c.R k l} {A : Ambient c.R Λ} {T w τ : ℚ}
  {𝓓 𝓑 : Finset ℚ} {δ : ℝ} {m : ℝ≥0} {I : X.Input A T} {S : Scheme.Size k l l' 𝓓} {μ : ScaledLengthModel c.M.X} {C : Chart c.R j} {F : Set (Letter c.R)}

variable (X C F) in
structure Chart.Shared where
  κ : (consts c.R)ˣ
  (g h : Letter c.R → Laurent.Sym)
  units (a b) : κ.1.1 * od (C.E a b) = C.E a b * κ
  trades (t) (i : Option _) : Commute κ.1.1 (shared (i.elim (X.lifts t).σ (X.lifts t).p))
  eq : ∀ p ∈ F, κ.1.1 * shared (g p • C.den p) = C.den p * κ ∧ κ.1.1 * shared (h p • C.num p) = C.num p * κ

theorem Chart.nonempty_shared (fin : F.Finite) (h : ∀ p ∈ F, C.Commutes p) : Nonempty (C.Shared X F) := by
  classical
  have := fin.to_subtype
  obtain ⟨κ, g, a, b, e⟩ := C.exists_unit (fun z : ℚ × Option _ => z.2.elim (X.lifts z.1).σ (X.lifts z.1).p) (y := Sum.elim (fun p : F => C.den p) fun p : F => C.num p)
    (Sum.rec (fun p a b => (h p p.2 a b).1) fun p a b => (h p p.2 a b).2)
  exact ⟨κ, fun p => if m : p ∈ F then g (.inl ⟨p, m⟩) else 1, fun p => if m : p ∈ F then g (.inr ⟨p, m⟩) else 1, a, fun t i => b (t, i),
    fun p m => by simp only [m, ↓reduceDIte]; exact ⟨e (.inl _), e (.inr _)⟩⟩

variable (X C A G) in
structure Chart.Takes (π : ℚ → ℚ → c.R → consts c.R) (δ : ℝ≥0∞) (t : ℚ) (U U' : Submodule Λ A.V) : Prop where
  le : U ≤ X.top A π t
  holds (a b) : A.Holds U' (C.E a b)
  near : G (A.im (C.L t) U) (A.im (C.E 0 0) U') ≤ δ ∧ G (A.im (C.E 0 0) U') (A.im (C.L t) U) ≤ δ

theorem Mimics.total {π δ t U U' W W'} (h : Mimics c X C A G π T m δ t) (free : A.IsShort G c.Y m) (u : C.Takes G X A π δ t U U') (v : C.Takes G X A π δ t W W') (le : X.rels A π t ≤ W) :
    G (X.top A π t) (U ⊔ W) ≤ G (A.Γ t) (U' ⊔ W') / (j + 1) + 4 * δ := by
  refine (h.back le_rfl (sup_le u.le v.le) (le_sup_of_le_right le) ((G.mono_left (by rw [← A.im_mul, h.source])).trans (near_trans
    (h.into (Z := A.Γ) ⟨⟨free.thick.1, fun _ _ _ _ t m => (free.thick.le t m).trans (by gcongr; simp)⟩, le_rfl⟩) (near_trans (C.corner_le (U' := U' ⊔ W') (fun _ _ => A.holds (C.const ..).1 _)
    (fun a b => ?_) le_rfl) ((G.mono_left (Submodule.map_sup ..).le).trans (near_sup ((G.anti_right (Submodule.map_mono le_sup_left)).trans u.near.2)
      ((G.anti_right (Submodule.map_mono le_sup_right)).trans v.near.2))))))).trans_eq (by ring)
  rw [sup_eq_iSup]; exact .iSup (Bool.rec (v.holds a b) (u.holds a b))

theorem Mimics.single {π δ t U U' V V' W W'} (h : Mimics c X C A G π T m δ t) (u : C.Takes G X A π δ t U U') (v : C.Takes G X A π δ t V V') (z : C.Takes G X A π δ t W W')
    (le : X.rels A π t ≤ W) : G (U ⊓ V) W ≤ G (U' ⊓ V') W' / (j + 1) + 4 * δ := by
  refine (h.back (inf_le_left.trans u.le) z.le le ((G.mono_left (Submodule.map_inf_le _)).trans (near_trans (near_inf u.near.1 v.near.1)
    (near_trans ((G.mono_left ?_).trans (C.corner_le (fun a b => (u.holds a b).inf (v.holds a b)) z.holds le_rfl)) z.near.2)))).trans_eq (by ring)
  rintro _ ⟨⟨ξ, a, rfl⟩, ζ, b, e⟩
  exact ⟨_, ⟨u.holds 0 0 ξ a, e ▸ v.holds 0 0 ζ b⟩, by rw [A.act_mul, C.units.mul]; rfl⟩

set_option maxHeartbeats 1600000 in
theorem Scheme.Input.Charted.mixes (h : I.Charted G G' w τ 𝓑 δ m S μ C) (s : C.Shared X F) {a ν δ'} {N : ℕ} (le : I.Rel ≤ A.Γ) (ma : a ∈ 𝓑) (high : ∀ t ∈ 𝓓, t + a ≤ τ)
    (lifts : ∀ Rel ≤ A.Γ, (∀ t a b, A.im (C.E a b) (Rel t) ≤ Rel t) → Lifts c X C A G μ.π (.ofReal δ / (j + 1)) 𝓓 F Rel) (scale : (N + 1) * μ.ν = ν) (window : ↑𝓓 ⊆ Icc w τ) (pδ : 0 ≤ δ')
    (given : ∀ p ∈ F, (p ∈ μ.𝓡.letters ∧ p.src ∈ 𝓓 ∧ p.tgt ∈ 𝓓) ∧
      G (A.im (shared (s.h p • C.num p)) (A.Γ (p.src - C.e) ⊓ (I.Rel p.src).comap (A.act (shared (s.g p • C.den p))))) (I.Rel p.tgt) ≤ .ofReal δ' ∧
      letI Z i t := A.Γ t ⊓ (I.Z i (t + a)).comap (A.act (c.Θ a))
      ∀ i, G (A.Γ p.src) (I.Rel p.src ⊔ Z i p.src) ≤ .ofReal δ' ∧ G (I.Rel p.tgt ⊓ Z i p.tgt) (Z (!i) p.tgt) ≤ .ofReal δ') : (I.present S).MixesInside G' a (c.Θ a) F ν (δ' + 4 * δ) := by
  have row (t) := Ambient.turn_eq (κ := s.κ) fun c => A.holds c.2 t
  have holds (i t) (x : consts c.R) : A.Holds (A.Γ t ⊓ (I.Z i (t + a)).comap (A.act (c.Θ a))) x := (A.holds x.2 t).inf ((I.holds i _ x).comap ((Layer.scalar_theta _).commute _).symm)
  have side (i t) := Ambient.turn_eq (κ := s.κ) (holds i t)
  have pa := h.pos.2 a ma
  have units (t a b) : A.im (C.E a b) (A.turn s.κ (I.Rel t)) ≤ A.turn s.κ (I.Rel t) := (A.turn_im (s.units a b) _).ge.trans <| (A.turn s.κ).monotone <|
    Submodule.map_le_iff_le_comap.2 (I.shut t (Layer.moveConsts odd ⟨_, (C.const a b).1⟩) (Layer.lies_odd _))
  replace lifts := lifts (A.turn s.κ <| I.Rel ·) (fun t => ((A.turn s.κ).monotone (le t)).trans (row t).le) units
  let z (t i) : consts c.R := μ.π (X.ω - 2 * X.w) t (od ((X.lifts t).q i)) * (⟨_, (C.const 0 0).1⟩ * s.κ)
  let r (t) := Function.surjInv S.onto (if m : t ∈ 𝓓 then .lift ⟨t, m⟩ else .gens)
  have fix (t i) : μ.π t t 1 * z t i = z t i := by simp only [z]; rw [← mul_assoc (μ.π t t 1), ← μ.is.isRep.mul (c := t) (s := 1) (by simpa using μ.𝓡.one_mem) (h.has.lifts t i), one_mul]
  have eq {t} (m : t ∈ 𝓓) : (coeffs ((I.present S).side true) (r t)).map (Layer.lin I.const (padded (z t))) = I.down (X.lift A μ.π (C.E 0 0) (A.turn s.κ <| I.Rel ·) t) := by
    rw [I.span_eq (I.line <| S.index ·) true (r t) (z := padded (z t)) (I.line_le S h.size _) (x := fun n => (padded (z t) n).1) (by simp [padded])]
    dsimp only [r]; rw [Function.surjInv_eq S.onto, dite_eq_left m, X.lift_turn (s.trades t)]
    exact congrArg (fun x => I.down ((X.values A (X.lifts t) (I.Rel t)).map (A.row x))) (funext fun n => congrArg Subtype.val (dite_eq_left n.2))
  have sub (t) : X.lift A μ.π (C.E 0 0) (A.turn s.κ <| I.Rel ·) t ≤ X.top A μ.π t := by
    rw [X.lift_turn (s.trades t)]
    rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
    rw [A.row_apply]; refine sum_mem fun i _ => ⟨_, A.holds (z t i).2 _ _ (A.maps (b := X.ω) (by rw [sub_sub_cancel]; exact shared_mem (I.den.2 t)) _ (m.1 i trivial)), ?_⟩
    rw [A.act_mul, ← Subring.coe_mul, fix]; rfl
  refine ⟨μ, N, r, (padded <| z ·), scale, h.has.theta a pa, h.mem, fun t => padded_rec (p := fun z => μ.π t t 1 * z = z) (mul_zero _) (fix t), fun p mp => ?_⟩
  obtain ⟨⟨mem, src, tgt⟩, defect, given⟩ := given p mp
  rw [← A.len_turn (κ := s.κ), A.turn_im (s.eq p mp).2, OrderIso.map_inf, row, A.turn_comap (s.eq p mp).1] at defect
  replace given (i) := And.intro ((A.len_turn (κ := s.κ) ..).trans_le (given i).1) ((A.len_turn (κ := s.κ) ..).trans_le (given i).2)
  simp only [OrderIso.map_inf _ (I.Rel _), OrderIso.map_sup, row, side] at given
  let B (i t) := X.rels A μ.π (t + a) ⊔ X.rows A μ.π T (I.Z i) (t + a)
  let Z (i t) := X.top A μ.π t ⊓ (B i t).comap (A.act (μ.π t (t + a) (c.Θ a)))
  have mimics {t} (m : t ∈ 𝓓) := (h.mimics t (window m)).imp_right (· a ma (high t m))
  have rels {t} (m : t ∈ 𝓓) (i) : X.rels A μ.π t ≤ Z i t := le_inf (le_sup_left.trans ((mimics m).1.sub le_rfl)) ((mimics m).2.rels.trans (Submodule.comap_mono le_sup_left))
  have one {t} (m : t ∈ 𝓓) : C.Takes G X A μ.π _ t _ (A.turn s.κ (I.Rel t)) := ⟨sub t, fun a b => Submodule.map_le_iff_le_comap.1 (units t a b), lifts.near m⟩
  have two {t} (m : t ∈ 𝓓) (i) : C.Takes G X A μ.π _ t (Z i t) _ := ⟨inf_le_left, fun a b => holds i t ⟨_, (C.const a b).1⟩, (mimics m).2.ker m (h.thick i)⟩
  have down (i t) : I.down (Z i t) ≤ (I.down (B i t)).comap (I.const (μ.π t (t + a) (c.Θ a))) :=
    Submodule.map_le_iff_le_comap.1 ((I.down_im (inf_le_left.trans (im_le _)) _).trans_le (I.down_mono (Submodule.map_le_iff_le_comap.2 inf_le_right)))
  have bound {t U U' x} (a : U ≤ A.Γ X.ω) (b : U' ≤ X.top A μ.π t) (l : x ≤ .ofReal δ') (le : G U U' ≤ x / (j + 1) + 4 * (.ofReal δ / (j + 1))) :
      G' (I.down U) (I.down U') ≤ .ofReal (μ.ν * (δ' + 4 * δ)) := by
    have := h.pos.1
    rw [← mul_div_assoc, ← ENNReal.add_div] at le
    grw [h.bound a (b.trans (im_le _)) le, l, ENNReal.ofReal_mul μ.pos.le, ENNReal.ofReal_add pδ (by positivity), ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat]
  refine ⟨mem, (high _ src).trans h.has.top, (high _ tgt).trans h.has.top, ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp only [eq src, eq tgt, h.rel_eq, show ev (c.Θ a) = c.Θ a from (Layer.scalar_theta _).ev_eq]
  · have top := (rels tgt true).trans inf_le_left
    rw [I.down_im ((sub _).trans (im_le _))]
    refine (G'.anti_right ?_).trans (bound ((Submodule.map_mono ((sub _).trans (im_le _))).trans (im_le _)) (sup_le (sub _) top) defect
      ((lifts.defect mp).trans (add_le_add le_rfl (le_mul_of_one_le_left' (by norm_num)))))
    rw [I.down_sup ((sub _).trans (im_le _)) (top.trans (im_le _))]
    exact sup_le_sup_left (le_inf ((I.down_mono (rels tgt true)).trans (down ..)) ((I.down_mono (rels tgt false)).trans (down ..))) _
  · rw [map_one, I.range_const]
    exact (G'.anti_right ((I.down_sup ((sub _).trans (im_le _)) (inf_le_left.trans (im_le _))).trans_le (sup_le_sup_left (down i _) _))).trans
      (bound (im_le _) (sup_le (sub _) inf_le_left) (given i).1 ((mimics src).1.total h.free (one src) (two src i) (rels src i)))
  refine (G'.mono ?_ (down (!i) _)).trans (bound (inf_le_left.trans ((sub _).trans (im_le _))) inf_le_left (given i).2 ((mimics tgt).1.single (one tgt) (two tgt i) (two tgt !i) (rels tgt _)))
  rintro _ ⟨⟨ξ, m, rfl⟩, ζ, k, e⟩
  have top := (h.mimics _ ⟨(window tgt).1.trans (le_add_of_nonneg_right pa), high _ tgt⟩).1.sub (I.le i) k
  exact ⟨ξ, ⟨m, sub _ m, (Submodule.sub_mem_iff_left (B i _) k).1 (ker_le i _ ⟨⟨_ - ζ, (map_sub ..).trans (sub_eq_zero.2 (e.trans (I.comm ..)).symm), rfl⟩,
    sub_mem (h.theta_le pa le_rfl ⟨ξ, ξ.2, rfl⟩) top⟩)⟩, rfl⟩

end FormsAsCovers.Summit.Robustness
