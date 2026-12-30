import Gln.GaussianModel.Varieties.Relation.SectionValue

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct MulOpposite
open RamanujanBound (IsHard copyAlong)
open Heart (Toric toric)
open Jets (Cx)
open Fintype (card)
variable {S : Blocks} {F R α ι κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype ι] [Fintype κ]

namespace Omega
variable {n : ℕ} {g : S.ι → ℤ} {X : Submodule R (α → R ⊗[Qbar] S.Ring)} {Z Z' : Submodule R (Unit → R ⊗[Qbar] S.Ring)}

theorem excess_pi_eq_sum₂ {V : Type} [AddCommGroup V] [Module R V] {A B : ι → Submodule R V} [∀ i, FinDim R (A i)] : exc (.pi .univ A) (.pi .univ B) = ∑ i, exc (A i) (B i) := by
  rw [exc, show Submodule.pi .univ A ⊓ .pi .univ B = .pi .univ fun i => A i ⊓ B i from SetLike.coe_injective Set.pi_inter_distrib.symm]; simp [Marked.rdim_submodule_pi_eq_sum, exc]

theorem hom_each : hom (mul R α <| axis S n ·) (terms n (X ⊓ each α Z) g) = hom (fun j => (mul R α (axis S n j)).compLeft Unit) fun T => cross (terms n X g T) Z :=
  let σ := (LinearEquiv.funUnique Unit R (α → R ⊗[Qbar] S.Ring)).symm
  (hom_map (j := σ.toLinearMap) σ.injective (fun _ _ => rfl) _).symm.trans <| congrArg (hom fun j => (mul R α (axis S n j)).compLeft Unit) <| funext fun _ =>
    Submodule.ext fun _ => (Submodule.mem_map_equiv _).trans (.trans
      ⟨fun h => ⟨fun _ => ⟨h.1, h.2.1⟩, (Submodule.mem_iInf _).1 h.2.2⟩, fun h => ⟨(h.1 ()).1, (h.1 ()).2, (Submodule.mem_iInf _).2 h.2⟩⟩ mem_cross.symm)

theorem excess_inf_each_le : exc (rows S R α g ⊓ (X ⊓ each α Z)) (rows S R α g ⊓ (X ⊓ each α Z')) ≤ card α * error Z Z' 1 g := by
  grw [← inf_assoc, ← inf_assoc, excess_inf_le₃, excess_eq_zero_of_le₂ inf_le_left, zero_add, error_one, show each α Z' = ⨅ a ∈ Finset.univ, Z'.comap (.funLeft R _ fun _ => a) by simp [each]]
  exact (excess_iInf_le₂ ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ => excess_map_eq_excess_comap.ge.trans (excess_mono₄ (A := rows S R _ g ⊓ Z)
    (by rintro _ ⟨r, m, rfl⟩; exact ⟨fun _ _ => m.1.1 a trivial, (Submodule.mem_iInf _).1 m.2 a⟩) le_rfl)).trans (by simp))

theorem rdim_free_inf_ker_turned {z : Heart.Stage R S.width} (closed : ∀ c f, ∀ v ∈ X, (v · * z.κ c ⊗ₜ f) ∈ X) (m : Matrix ι κ R) (d) :
    rdim R ↥(free ι z n X d ⊓ (turned α z n (m.map (· ⊗ₜ 1))).ker) = (card ι - mrank m) * card z.μ * rdim R ↥(rows S R α (S.degree n d) ⊓ X) := by
  let x := ((((S.marked R 1).along z.κ.toRingHom).pi α).restrict (rows S R α (S.degree n d) ⊓ X) fun _ v m => ⟨fun a t => mul_mem _ (m.1 a t), closed _ _ v m.2⟩).pi z.μ
  have : FinDim R x.top := finDim_pi fun _ => rows S R α (S.degree n d) ⊓ X
  let σ : (α → ι × z.μ → R ⊗[Qbar] S.Ring) ≃ₗ[R] ι → z.μ → α → R ⊗[Qbar] S.Ring :=
    { toFun r k b a := r a (k, b), invFun r a k := r k.1 k.2 a, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  rw [show _ ⊓ _ = ((x.pi ι).top ⊓ (x.mat m).ker).comap σ.toLinearMap from Submodule.ext fun r => and_congr ?_ ?_, realModuleDim_congr (σ.ofSubmodule' _),
    eq_sub_of_add_eq (realModuleDim_inf_ker_add_map ..), rdim_map_mat_eq_mul_mrank, show rdim R (x.pi ι).top = _ from Marked.rdim_submodule_pi_eq_sum fun _ => x.top,
    show rdim R x.top = _ from Marked.rdim_submodule_pi_eq_sum fun _ => rows S R α (S.degree n d) ⊓ X]
  · simp; ring
  · exact mem_cross.trans ⟨fun h k t b _ => ⟨fun a _ => h.1 a _ t, h.2 _⟩, fun h => ⟨fun a k t => (h k.1 t k.2 t).1 a t, fun k => (h k.1 trivial k.2 trivial).2⟩⟩
  · have (a l b : _) : turned α z n (m.map (· ⊗ₜ 1)) r a (l, b) = x.mat m (σ r) l b a := (pulled_apply ..).trans <| by
      simp [show ∀ c, z.pull n (c ⊗ₜ 1) = _ from (z.exists_pull n).choose_spec.1, Matrix.diagonal_apply, Fintype.sum_prod_type, x, σ]
    exact ⟨fun h => funext₃ fun l b a => (this ..).symm.trans (congrFun₂ h a _), fun h => funext₂ fun a k => (this ..).trans (congrFun₃ h k.1 k.2 a)⟩

def euler {tw} (L : Cx (toric R S.width) tw) (p : ℕ) (last : ℝ) (τ : ℤ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ Finset.range p, (-1) ^ q * card (L.V (q + 2)) * τ (tw (q + 2) + a) + (-1) ^ p * last * τ (tw (p + 2) + a)

end Omega

namespace Germs
open Omega
variable {γ : Germs F R} {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ} {W : Problem S F α} {δ : ℝ} {b : S.ι → ℝ} [IsHard (lin F)] [IsHard (lin R)] [γ.HasSections]

omit [IsHard (lin R)] in
theorem _root_.GaussianVarieties.Omega.solutions_oddPart (n) (P : Problem S R α) : solutions n spare (P.map odds) = solutions n (copyAlong (od.trans (ev.trans ev))) P := by
  ext; rw [mem_solutions, mem_solutions, Problem.map, Set.forall_mem_image]; simp only [← FormsAsCovers.Hall.Angles.Values.copy_copy od]; rfl

omit [IsHard (lin F)] [IsHard (lin R)] [γ.HasSections] in
theorem RegularFrom.mono {a b} (h : γ.RegularFrom a W) (l : a ≤ b) : γ.RegularFrom b W := ⟨h.1, fun _ k => h.2 _ fun j => (Nat.cast_le.2 l).trans (k j)⟩

variable (γ) in
structure Transverse (G : Option S.Spot → F) : Prop where
  regular : γ.RegularFrom S.room (tuple (·.mark) G)
  both {α : Type} [Fintype α] {W : Problem S F α} : γ.RegularFrom S.room W → ∀ a : ℤ, 2 * S.room ≤ a → ∀ ε > 0, ∀ᶠ s in atTop, ∀ᶠ i in γ.filter,
    hom (mul R α <| axis S (γ.n i) ·) (terms (γ.n i) (Omega.both (γ.n i) (γ.lifted W i) s (γ.stage G i)) (S.degree (γ.n i) a)) ≤ ε * S.volume (γ.n i)

omit [IsHard (lin F)] [IsHard (lin R)] [γ.HasSections] in
variable (γ S) in
theorem regular_empty : γ.RegularFrom S.room (∅ : Problem S F α) := ⟨Set.countable_empty, fun a l => γ.defect_nonneg.antisymm' <|
  le_of_tendsto' (γ.tendsto_lift (Problem.tame_homology a) Set.finite_empty) fun i => div_nonpos_of_nonpos_of_nonneg (by
    dsimp only; rw [show Problem.map _ ∅ = Problem.map id (∅ : Problem S R α) by simp [Problem.map], homology_eq,
      show solutions _ _ (∅ : Problem S R α) = ⊤ from eq_top_iff.2 fun _ _ => mem_solutions.2 (by simp)]
    exact S.divides_room.hom_le (γ.pos i) (γ.le_round l i)) (γ.vol_pos S i).le⟩

variable (γ) in
theorem exists_transverse (d : δ ∈ Set.Ioc 0 1) (high : ∀ k, (2 * S.room : ℕ) ≤ b k) : ∃ c G, γ.Models (Blocks.Spot.dual δ) b c G ∧ γ.Transverse G := by
  replace high (k) : (S.room + S.room : ℝ) ≤ b k := by simpa [two_mul] using high k
  have low (k) : S.room ≤ b k := (le_add_of_nonneg_left (by simp)).trans (high k)
  obtain ⟨N, ⟨G, model⟩, big⟩ := ((tendsto_natCast_atTop_atTop.eventually (γ.eventually_models (Blocks.Spot.dual δ) (pos_of_high low))).and (γ.eventually_finrank_le b)).exists
  let j : S.Spot × Unit ⊕ (∅ : Problem S F Unit) → S.Spot := Sum.elim (·.1) (·.2.elim)
  have mod : γ.Models (Sum.elim (·.1.dual δ) (·.1.1)) b N (G <| ·.map j) := by
    rw [show (Sum.elim (·.1.dual δ) (·.1.1) : S.Spot × Unit ⊕ (∅ : Problem S F Unit) → _) = fun k => (j k).dual δ from funext (Sum.rec (fun _ => rfl) (·.2.elim))]
    exact IsModel.reindex model j
  have refl {R : Type} [OpField R] (x : R) : copyAlong (Equiv.toEmbedding 1) x = x := by rw [Angles.Exact.copy_perm, one_smul]
  have eq : problem (·.mark) (∅ : Problem S F Unit) (copyAlong (Equiv.toEmbedding 1) <| G <| ·.map j) = .range fun k : Option S.Spot => (k.elim .zero (·.mark), fun _ => G k) := by
    have (y : Unit) (c : F) : Pi.single y c = fun _ : Unit => c := funext fun _ => Pi.single_eq_same ..
    simp only [refl (R := F)]; ext; simp [problem, j, Option.exists, this, Prod.exists (β := Unit), -Prod.exists, eq_comm]
  have det := (room_spec S).2.2.1 δ d
  have reg := regular_problem d det (γ.regular_empty S) high mod big (e := Equiv.toEmbedding 1) (by simp)
  have like := like_omega det low Set.countable_empty mod big (e := Equiv.toEmbedding 1) (by simp) (Omega.copy R od)
  rw [eq] at reg like
  refine ⟨_, G, model, by rwa [tuple, Conds.problem, ← Set.range_comp], fun {α} _ W r a l ε pos => ?_⟩
  have null := like.null (by simpa using model.1) (b := fun _ => a) (fun _ => mod_cast by omega) (Y := fun i => solutions (γ.n i) spare (γ.lifted W i))
    (fun _ _ _ => mul_mem_solutions (fun _ _ _ => spare_eq (R := R) _ ▸ commute_halves ..) 1) (fun ε p =>
      (keeps (a := fun _ => a) (fun _ => closed_solutions) (fun _ => r.nullAt (od.trans (ev.trans ev))) d (fun _ => mod_cast by omega) low p).mono fun i k => by
        dsimp only; rw [solutions_oddPart, show solutions _ _ (γ.chosenLift (∅ : Problem S F Unit) i) = ⊤ from eq_top_iff.2 fun _ _ => mem_solutions.2 (by simp [chosenLift])]; exact k.1) _ (half_pos pos)
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt (half_pos pos) (2 * card (Finset (Fin (S.width + 1))) * card α)
  filter_upwards [(Finset.insertNone.monotone.tendsto_atTop_finset fun j : Option S.Spot => ⟨j.toFinset, by simp⟩).eventually <| eventually_all.2 fun T : Finset (Fin (S.width + 1)) =>
    (lifts_honest_of_countable reg.1).errors (x := fun i k _ => γ.stage G i k) (fun _ _ => γ.is_lift _) (Omega.copy R od) (fun _ => a + T.card) p] with s near
  filter_upwards [null, eventually_all.2 near] with i null near
  rw [← hom_each] at null
  rw [show S.degree _ a = _ from (γ.round_int a i).symm, Omega.both, show piece _ s (γ.stage G i) = .range fun k : s.insertNone => (k.1.elim .zero (·.mark), fun _ => γ.stage G i k) by
    rw [piece, Conds.problem, Conds.ofTuple, Set.image_image, Set.image_eq_range]; simp only [one_mul]; rfl]
  refine (sub_le_iff_le_add.1 (abs_le.1 (homology_sub ..)).2).trans ((add_le_add (b := ε / 2 * S.volume (γ.n i)) ?_ null).trans (by linarith))
  simp only [fun T : Finset (Fin (S.width + 1)) => γ.round_add (S := S) (fun _ => a) T.card i] at near
  rw [excess_pi_eq_sum₂, excess_pi_eq_sum₂]
  refine (add_le_add (Finset.sum_le_sum fun T _ => excess_inf_each_le.trans (mul_le_mul_of_nonneg_left (near T).2 (card α).cast_nonneg))
    (Finset.sum_le_sum fun T _ => excess_inf_each_le.trans (mul_le_mul_of_nonneg_left (near T).1 (card α).cast_nonneg))).trans ?_
  grw [← lt.le]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith

variable [DecidableEq α] (t : γ.Test (2 * S.room) μ) (d : δ ∈ Set.Ioc 0 1) (reg : γ.RegularFrom S.room W)

variable (γ μ W δ) in
abbrev ToricBundleValue (a : ℤ) (f : Matrix ι κ (Toric R S.width)) := γ.Val (2 * S.room) μ (Blocks.Spot.dual δ) (γ.type (γ.scale S) fun i => sheaf (γ.n i) (γ.lifted W i) a f)

include t d reg

theorem worth_sub_of_split {tw} {L : Cx (toric R S.width) tw} {c} (split : ∀ n, L.Split c n) {a : ℤ} (high : ∀ p, 2 * S.room ≤ tw p + a) {r r'}
    (x : γ.ToricBundleValue μ W δ (tw 2 + a) (0 : Matrix (L.V 2) Unit _) r) (y : γ.ToricBundleValue μ W δ (tw 2 + a) (L.d 1) r') : γ.ToricBundleValue μ W δ (tw 1 + a) (L.d 0) (r - r') := by
  obtain ⟨m, C, key⟩ := exists_exact (α := α) split
  let X (i) := sheaf (γ.n i) (γ.lifted W i) (tw 2 + a) (0 : Matrix (L.V 2) Unit _)
  let Y (i) := sheaf (γ.n i) (γ.lifted W i) (tw 1 + a) (L.d 0)
  let φ (i) := turned α (Omega.stage S R (γ.n i)) (γ.n i) (L.d 1)
  have lin (i) : (X i).Linear (Y i) (φ i) := fun c r => funext fun a => pulled_mul _ (fun b => stage_κ (S := S) b ▸ commute_halves ..) 1 _ (r a)
  have all (i) : (turned α (Omega.stage S R (γ.n i)) (γ.n i) (0 : Matrix (L.V 2) Unit _)).ker = ⊤ := eq_top_iff.2 fun v _ => turned_zero _ _ v
  have le {η ε} (lt : C * η < ε) (i) : C * (card (Omega.stage S R (γ.n i)).μ * (η * S.volume (γ.n i))) ≤ ε * γ.scale S i := by
    have := γ.scale_pos S i; grw [← lt.le]; linarith
  refine Val.quotient t (X := fun i => ⟨(X i).act, (X i).top, Sum.elim (X i).mark fun j => ((Y i).cond j).comap (φ i), (X i).act_top,
      fun c j v m => by cases j; exacts [(X i).act_mark c m, (lin i c v).symm.subst (motive := (· ∈ (Y i).cond _)) ((Y i).act_cond c m)]⟩) (y := Y) (φ := φ) (γ.scale_pos S)
    (((lifts_honest_of_countable reg.1).tight.copy od).isRational (by have := high 2; omega) (Jets.Scale.maps_zero (a := tw 2 + a) (b := 0) (κ := Unit)) _ (fun _ => rfl) (fun _ => rfl) ?_) lin
    (fun i => Submodule.map_le_iff_le_comap.2 fun v m => ⟨turned_mem closed_spare (L.maps 1).cast m.1, (turned_mul ..).trans (by rw [L.d_d 0, turned_zero])⟩) (fun _ _ _ _ => .rfl)
    (fun i p v m => (sheaf_mark (f := L.d 0) (P := γ.lifted W i) (d := tw 1 + a)).2 fun a k => ?_) (fun i s v => ?_) (fun ε p => ?_) (fun b l => ?_) x y
  · rintro (p | _ | p)
    · exact ⟨p.mark, L.V 2, 1, _, Jets.Scale.maps_one, fun i r => (sheaf_mark (f := (0 : Matrix (L.V 2) Unit _)) (P := γ.lifted W i) (d := tw 2 + a)).trans (by simp [Matrix.comp_one])⟩
    · exact ⟨.zero, _, L.d 1, tw 1 + a, (L.maps 1).cast, fun i r => by rw [Blocks.mark_zero (γ.un_pos_blocks S i)]; exact ⟨congrFun₂, funext₂⟩⟩
    · exact ⟨p.mark, _, L.d 1, tw 1 + a, (L.maps 1).cast, fun i r => sheaf_mark (r := φ i r) (f := L.d 0) (P := γ.lifted W i) (d := tw 1 + a)⟩
  · exact sum_mem fun l _ => mul_mem_mark (m.2 a trivial l trivial) _
  · show _ = (X i).solve s v ⊓ _; rw [solve_sheaf (γ.pos i), solve_sheaf (γ.pos i), all, inf_top_eq]
  · obtain ⟨η, p, lt⟩ := exists_pos_mul_lt p C
    filter_upwards [(eventually_all_finset (.Iic (m, m))).2 fun q _ => reg.nullAt (od.trans (ev.trans ev)) (a := fun _ => (tw q.1 + (a + q.2) : ℤ))
      (fun _ => mod_cast by have := high q.1; omega) η p] with i h
    refine le_of_eq_of_le (by rw [show (X i).top = _ ⊓ _ from rfl, all, inf_top_eq]; rfl) ((key _ _ _ a _ (by positivity) (closed_spare (P := γ.lifted W i)) fun p x q y => ?_).trans (le lt i))
    have := h (p, q) (by simp [x, y]); rwa [γ.round_int, ← solutions_oddPart] at this
  · obtain ⟨c, G, mod, tr⟩ := γ.exists_transverse d l
    refine ⟨c, G, mod, fun ε p => ?_⟩
    obtain ⟨η, p, lt⟩ := exists_pos_mul_lt p C
    filter_upwards [(eventually_all_finset (.Iic (m, m))).2 fun q _ => tr.both reg (tw q.1 + (a + q.2)) (by have := high q.1; omega) η p] with s h
    filter_upwards [(eventually_all_finset _).2 h] with i h
    show exc _ (((X i).solve s _).map _) ≤ _
    rw [solve_sheaf (γ.pos i), solve_sheaf (γ.pos i), all, inf_top_eq]
    exact (key _ _ _ a _ (by positivity) closed_both fun p x q y => h (p, q) (by simp [x, y])).trans (le lt i)

theorem exists_toricBundleValue_euler : ∃ τ : ℤ → ℝ, (∀ a N W', 2 * S.room ≤ a → γ.IsOmega W (a, δ) N W' → γ.RegularFrom S.room W' → τ a = N * μ W') ∧
    (∀ a : ℤ, 2 * S.room ≤ a → ∀ (ι κ : Jets.Idx) (m : Matrix ι κ R), γ.ToricBundleValue μ W δ a (m.map (· ⊗ₜ 1)) ((card ι - mrank m) * τ a)) ∧
    ∀ {p tw} {L : Cx (toric R S.width) tw} {c}, (∀ n, L.Split c n) → ∀ {m : Matrix _ _ R}, m.map (· ⊗ₜ 1) = L.d (p + 1) → ∀ a, (∀ p, 2 * S.room ≤ tw p + a) →
      γ.ToricBundleValue μ W δ (tw 1 + a) (L.d 0) (euler L p (mrank m) τ a) := by
  have one {a N W'} (o : γ.IsOmega W (a, δ) N W') (r : γ.RegularFrom S.room W') {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ R) :
      γ.ToricBundleValue μ W δ a (m.map (· ⊗ₜ 1)) ((card ι - mrank m) * (N * μ W')) := by
    obtain ⟨θ, v, lim⟩ := o.exists_val reg.1 (r.mono (by omega)) t
    convert v.smul (c := card ι - mrank m) (by have := realDim_ker_add_lrank m.vecMulLinear; simp at this; simp [← this, mrank])
    refine funext₂ fun s v => (((lim s v).const_mul _).congr fun i => ?_).limUnder_eq
    have := left_ne_zero_of_mul (γ.scale_pos S i).ne'
    rw [solve_sheaf (γ.pos i), rdim_free_inf_ker_turned closed_both, scale]; field_simp
  choose! τ val using fun (a : ℤ) (l : 2 * S.room ≤ a) => show ∃ r, ∀ (ι κ : Jets.Idx) (m : Matrix ι κ R), γ.ToricBundleValue μ W δ a (m.map (· ⊗ₜ 1)) ((card ι - mrank m) * r) by
    lift a to ℕ using by omega
    obtain ⟨N, -, W', o, r⟩ := reg.exists_omega (s := (a, δ)) (by omega) d
    exact ⟨_, fun _ _ => one o r⟩
  refine ⟨τ, fun a N W' l o r => by simpa using (val a (by omega) (.of Unit) (.of Unit) 0).unique t (one o r 0), val, fun {p} => ?_⟩
  have free (ι : Jets.Idx) (a : ℤ) (l : 2 * S.room ≤ a) : γ.ToricBundleValue μ W δ a (0 : Matrix ι Unit _) (card ι * τ a) := by simpa using val a l ι (.of Unit) 0
  induction p with
  | zero =>
    intro tw L c split m e a high
    convert worth_sub_of_split t d reg split high (free _ _ (high 2)) (e ▸ val _ (high 2) _ _ m) using 1; simp [euler]; ring
  | succ p ih =>
    intro tw L c split m e a high
    convert worth_sub_of_split t d reg split high (free _ _ (high 2)) (ih (L := L.tail) (fun _ => (split _).tail) e a fun _ => high _) using 1
    simp [euler, Finset.sum_range_succ', pow_succ]; ring

end Germs
end GaussianVarieties
