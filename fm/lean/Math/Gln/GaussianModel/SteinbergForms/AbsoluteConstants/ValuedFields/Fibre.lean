import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Socle
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.LatticeField

noncomputable section
namespace SteinbergForms.Absolute.Valued
open GaussianFoundations Lin.Sub Filter Topology
open GaussianFoundations.Laurent (Op Sym Lies Nominal exists_lies)
open scoped GaussianFoundations.Laurent
open SteinbergRankThree.Bundles.DeFinettiTheory (stable mem_graph)
variable {R : Type} [Ring R] {N : Lin} [Ranked N] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {ϖ : R} {s : Set R} {Y : Subs R ι} {U V : Set Site}

theorem IsKernel.rk_of_conj (k : IsKernel s Y) {a b : R →+* Op N} {I : Type*} {l : Filter I} [l.NeBot] {θ : I → (Op N)ˣ}
    (h : ∀ r, Tendsto (fun i => ‖a r - (θ i)⁻¹ * b r * θ i‖) l (𝓝 0)) : rk (Y ⟨N, b⟩) = rk (Y ⟨N, a⟩) := by
  have bij i := Op.isUnit_iff_bijective.1 (θ i).isUnit
  have : Tendsto (fun i => dist (Y ⟨N, a⟩) ((each (θ i).1).preimage (Y ⟨N, b⟩))) l (𝓝 0) := by
    induction k with
    | @graph r _ =>
      have e i : (each (θ i).1).preimage (b r).graph = ((θ i)⁻¹ * b r * θ i : Op N).graph := by
        ext v; rw [mem_graph, ← (bij i).1.eq_iff, ← Op.mul_apply]; simp [mem_graph, ← mul_assoc]
      simpa only [e, Op.dist_graph, mul_zero] using (h r).const_mul 2
    | @bot ι _ => simpa only [fun i => (each (ι := ι) (θ i).1).injective_iff.1 (bij i).1.comp_left, dist_self] using tendsto_const_nhds
    | inf _ _ x y => exact squeeze_zero (fun _ => dist_nonneg) (fun _ => by rw [Lin.Map.preimage_inf]; exact dist_inf_inf ..) ((x.add y).trans_eq (by simp))
    | comap f _ x => exact squeeze_zero (fun _ => dist_nonneg) (fun _ => (dist_comap_le f _ _).trans' (by apply le_of_eq; congr 1; ext; simp)) x
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun i => ?_) ((continuous_rk.tendsto _).comp (tendsto_iff_dist_tendsto_zero.2 (this.congr fun _ => dist_comm ..)))
  rw [Function.comp, ← (each (θ i).1).rk_image_eq (Lin.Map.preimage ..) (bij i).1.comp_left, Lin.Map.image_preimage,
    (each (θ i).1).surjective_iff.1 (bij i).2.comp_left, top_inf_eq]

def Mod.formulas (T : Mod R) (s : Set R) : Class T.N where
  Mem X := ∃ Y, IsFormula s Y ∧ Y T = X
  top := ⟨_, IsKernel.top.formula, rfl⟩
  inf := fun ⟨_, x, e⟩ ⟨_, y, e'⟩ => ⟨_, x.inf y, by rw [e, e']⟩
  map {_ _ _ _ f _} := fun ⟨_, x, e⟩ => ⟨_, x.map f, by rw [e]⟩
  comap {_ _ _ _ f _} := fun ⟨_, x, e⟩ => ⟨_, x.comap f, by rw [e]⟩

theorem IsFormula.tight {T : Mod R} {Z : T.N.Sub α} (y : IsFormula s Y) (st : ∀ a ∈ s, SteinbergRankThree.Bundles.DeFinettiTheory.stable (T.act a) Z)
    (le : ∀ {ι : Type} [Finite ι] {X : T.N.Sub ι}, T.formulas s X → rk (X.tens Z) ≤ rk X * rk Z) : rk ((Y T).tens Z) = rk (Y T) * rk Z := by
  let p {ι : Type} [Finite ι] (X : T.N.Sub ι) := T.formulas s X ∧ rk (X.tens Z) = rk X * rk Z
  have split {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : p X → p (X ⊓ ker f) ∧ p (X.map f) := fun ⟨m, e⟩ => by
    have a : T.formulas s (X ⊓ ker f) := by in_class
    have b : T.formulas s (X.map f) := by in_class
    have := rk_exact (Subquot.mat α f) (X.tens Z)
    rw [show X.tens Z ⊓ ker (Subquot.mat α f) = (X ⊓ ker f).tens Z by ext; simp [funext_iff, forall_and, forall_comm (α := κ), and_right_comm]] at this
    have := rk_mono (show (X.tens Z).map (Subquot.mat α f) ≤ (X.map f).tens Z from le_inf
      ((Lin.Sub.map_mono _ inf_le_left).trans (SteinbergRankThree.Bundles.DeFinettiTheory.left_map f X).ge) (map_le_iff.2 fun v m => by simpa using right_le_comap Z f m.2))
    have := congrArg (· * rk Z) (rk_exact f X)
    exact ⟨⟨a, by linarith [le a, le b]⟩, b, by linarith [le a, le b]⟩
  have key {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X X'} (x : p X) (y : p X') : p (X ⊓ Lin.Sub.comap f X') := by
    convert (split .fst (split (f.comp .fst - .snd) (X := X.prod X') ⟨Class.prod _ x.1 y.1, by simp [RankTwoForms.Eigen.rk_prod_tens, x.2, y.2, add_mul]⟩).1).2 using 1
    ext; rw [mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero]
  have top {ι : Type} [Finite ι] : p (⊤ : T.N.Sub ι) := ⟨Class.top _, by rw [show (⊤ : T.N.Sub ι).tens Z = Z.right ι by ext; simp]; simp⟩
  refine (y.mem (P := ⟨p, top, fun h k => by simpa using key 1 h k, fun h => (split _ h).2, fun h => by simpa using key _ top h⟩) fun a m => ?_).2
  have f : T.formulas s (T.act a).graph := ⟨_, (IsKernel.graph m).formula, rfl⟩
  exact ⟨f, (le f).antisymm ((RankTwoForms.Eigen.preserves_iff_rk (a := SteinbergRankThree.Bundles.DeFinettiTheory.toMap (T.act a))).1 fun x h _ => st a m _ (h ()))⟩

theorem exists_inside (C : N.Sub α) : ∃ (G : Lin) (_ : Ranked G) (ψ : Lax N G), ∀ ⦃ι : Type⦄ [Finite ι] (X : N.Sub ι),
    rk C * rk (ψ X) = rk (X.tens C) ∧ (∀ Y, ψ (X ⊓ Y) = ψ X ⊓ ψ Y) ∧ ∀ ⦃κ : Type⦄ [Finite κ] (f : Mat κ ι), ψ (X.comap f) = (ψ X).comap f := by
  obtain rfl | l := eq_bot_or_bot_lt C
  · exact ⟨N, ‹_›, (Hom.id N).toLax, by simp [tens]⟩
  let S : Subquot N α := ⟨_, _, l⟩
  exact ⟨_, inferInstance, S.lax, fun _ _ X => ⟨by simpa [Subquot.size, S] using! S.rk_induce (X.left α), lax_inf rfl X, fun _ _ => lax_comap rfl X⟩⟩

variable [MulSemiringAction Sym R]

abbrev Mod.copy (T : Mod R) (g : Sym) : Mod R := T.comap (MulSemiringAction.toRingHom _ _ g)

variable (R) in
class Exchangeable : Prop extends Nominal R where
  commute {a b : R} : a ⫫ b → Commute a b
  symm {ι : Type} [Finite ι] {K : Subs R ι} (T : Mod R) (g) : IsKernel .univ K → rk (K (T.copy g)) = rk (K T)

variable (ϖ) in
structure Fibre where
  L : Mod R
  G : Lin
  [ranked : Ranked G]
  q {ι : Type} [Finite ι] : Subs R ι → G.Sub ι
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {Y : Subs R ι} {Z : Subs R κ} : (∀ T, Y T ≤ (Z T).comap f) → q Y ≤ (q Z).comap f
  rk_eq {ι : Type} [Finite ι] {Y : Subs R ι} : IsFormula .univ Y → rk (q Y) = rk (Y L)
  symm {ι κ : Type} [Finite ι] [Finite κ] {Y : Subs R ι} (f : Mat κ ι) (g) : IsFormula .univ Y → rk ((q fun T => Y (T.copy g)).comap f) = rk ((q Y).comap f)
  tens_le {ι κ : Type} [Finite ι] [Finite κ] {Y : Subs R ι} {Z : Subs R κ} {V U : Set Site} : V.Countable → U.Countable → Disjoint V U →
    IsFormula {a | Lies V a} Y → IsFormula {a | Lies U a} Z → rk ((q Y).tens (q Z)) ≤ rk (Y L) * rk (Z L)
  integral (a) : (q fun T => (T.act a).graph).comap .inr = ⊥
  zero : (q fun T => (T.act ϖ).graph) ≤ ker .snd
  ne_zero : L.act ϖ ≠ 0
attribute [instance] Fibre.ranked

variable [Exchangeable R]

theorem IsFormula.rk_copy (y : IsFormula s Y) (T : Mod R) (g) : rk (Y (T.copy g)) = rk (Y T) := by
  obtain ⟨μ, _, K, p, k, rfl⟩ := y.univ
  linear_combination rk_exact p (K (T.copy g)) - rk_exact p (K T) + Exchangeable.symm T g k - Exchangeable.symm T g (k.inf (.comap p .bot))

variable (R) in
theorem exists_move (v : V.Countable) (u : U.Countable) (d : Disjoint V U) :
    ∃ e : R →+* R, (∀ s : Finset R, ∃ g : Sym, ∀ a ∈ s, e a = g • a) ∧ (∀ a, Lies V a → e a = a) ∧ ∀ a, Lies Uᶜ (e a) := by
  classical
  obtain ⟨j, r, fix⟩ := Nullstellensatz.Correction.exists_embedding v u d
  choose S c l using exists_lies (α := R)
  choose g k using fun a => Site.exists_extend (c a) j.injective.injOn
  have eq {a T} {h : Sym} (t : Lies T a) (e : ∀ s ∈ T, h s = j s) : g a • a = h • a := ((l a).inter t).congr fun s m => (k a s m.1).trans (e s m.2).symm
  have fin (s : Finset R) : ∃ h : Sym, ∀ a ∈ s, g a • a = h • a :=
    (Site.exists_extend (s.countable_toSet.biUnion fun a _ => c a) j.injective.injOn).imp fun h e a m => eq (l a) fun s n => e s (Set.mem_biUnion m n)
  refine ⟨.mk' ⟨⟨fun a => g a • a, smul_one _⟩, fun a b => ?_⟩ fun a b => ?_, fin, fun a l => (eq (h := 1) l fun s m => (fix s m).symm).trans (one_smul ..),
    fun a => ((l a).image _).mono (r ▸ fun _ ⟨s, m, e⟩ => ⟨s, (k a s m).symm.trans e⟩)⟩
  · obtain ⟨h, e⟩ := fin {a, b, a * b}; simp [-smul_mul', e]; exact smul_mul' ..
  · obtain ⟨h, e⟩ := fin {a, b, a + b}; simp [-smul_add, e]; exact smul_add ..

theorem Tower.Last.fibre {H : Tower ϖ} (last : H.Last) (fix : Lies ∅ ϖ) : Nonempty (Fibre ϖ) := by
  have u := Nat.hyperfilter_le_atTop
  obtain ⟨L, lim⟩ := Mod.exists_limit (hyperfilter ℕ) fun i => H.T (3 * i)
  have gen {ι : Type} [Finite ι] {Y : Subs R ι} (y : IsFormula .univ Y) := (y.continuous.tendsto _).comp lim
  choose G _ ψ h using fun i => exists_inside (tors ((H.T (3 * i)).act ϖ) 1 : Lin.Sub _ Unit)
  let Λ := ultra (hyperfilter ℕ) G
  let P {ι : Type} [Finite ι] (X : ∀ i, (H.T (3 * i)).N.Sub ι) := Λ.lim fun i => ψ i (X i)
  have com {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) (X) : (P X).comap f = P fun i => (X i).comap f := by simp [P, (h _ _).2.2]
  have t {ι : Type} [Finite ι] (X : ∀ i, (H.T (3 * i)).N.Sub ι) :
      Tendsto (fun i => (3 * i : ℕ) * rk (X i ⊓ tors ((H.T (3 * i)).act ϖ) 1)) (hyperfilter ℕ) (𝓝 (rk (P X))) := by
    refine (Λ.tendsto_rk _).congr' (u ((eventually_gt_atTop 0).mono fun i p => ?_))
    have a := (h i (X i)).1
    have b := H.rk_tors (ι := Unit) (show 1 ≤ 3 * i by omega)
    simp only [rk_tens_tors, Nat.card_unique, Nat.cast_one] at a b
    linear_combination (3 * i : ℕ) * a - rk (ψ i (X i)) * b
  refine ⟨L, _, fun Y => P fun i => layer ϖ i _ (Y _), fun {_ _ _ _ f Y Z} l => ?_, fun y => ?_, fun f g y => ?_, fun {_ _ _ _ Y Z V U} v c d y z => ?_, fun a => ?_, ?_, fun e => ?_⟩
  · rw [com]
    exact Λ.lim_mono (.of_forall fun i => (ψ i).mono (map_le_iff.1 (le_inf
      ((map_mono f inf_le_left).trans ((down_map f).ge.trans (down_mono (map_le_iff.2 (l _))))) (map_le_tors f inf_le_right))))
  · obtain ⟨x, a, b, -⟩ := H.exists_layers y
    exact (tendsto_nhds_unique (t _) (by simpa only [layer, inf_right_idem] using b.mono_left u)).trans (tendsto_nhds_unique (a.mono_left u) (gen y))
  · simp only [com]
    refine tendsto_nhds_unique ((t _).congr fun i => congrArg _ ?_) (t _)
    simpa [layer, fix.fixed] using (((y.layer ϖ i).comap f).inf (IsKernel.tors (ϖ := ϖ) (n := 1)).formula).rk_copy (H.T (3 * i)) g
  · obtain ⟨e, fin, same, off⟩ := exists_move R v c d
    have p := same ϖ (fix.mono (by simp))
    let H' : Tower ϖ := ⟨fun n => (H.T n).comap e, H.central, fun _ _ K m n k l => by simpa [p] using H.trunc (k.pull e (Set.mapsTo_univ ..)) l⟩
    have q {ι : Type} [Finite ι] {K : Subs R ι} (k : IsKernel .univ K) (n) : H'.len K n = H.len K n := by
      obtain ⟨s, k⟩ := k.formula.exists_finset
      obtain ⟨g, q⟩ := fin s
      exact congrArg _ ((congrArg rk (k.agree (e := e) (e' := MulSemiringAction.toRingHom _ _ g) q (H.T n))).trans (k.rk_copy _ g))
    have last' : H'.Last := fun P Q s t a b l _ _ K n k => (last P Q a b (fun _ _ K n k => q k n ▸ l n k) n k).trans (q k n).symm
    have y' (T : Mod R) : Y (T.comap e) = Y T := y.agree (e' := .id R) same T
    obtain ⟨w, a, low, high, -⟩ := H.exists_layers z.univ
    obtain rfl := tendsto_nhds_unique (a.mono_left u) (gen z.univ)
    refine last'.tens_le u y.univ (Z := fun i => Z (H.T (3 * i))) (fun i a => z.stable (fun b m => Exchangeable.commute ((off a).apart m disjoint_compl_left)) _)
      (by simpa only [H', y'] using! gen y.univ) (by simpa [H', layer, p] using low) (by simpa [H', layer, p] using high) ?_
    convert t fun i => (layer ϖ i _ (Y _)).tens (layer ϖ i _ (Z _)) using 3 with i
    · rw [inf_eq_left.2]; simp [H', layer, p, y']
      exact fun v m => mem_tors.2 fun k => mem_tors.1 (mem_inf.1 ((mem_tens.1 m).1 k.2)).2 k.1
    · simp [P, tens, (h _ _).2.1]
  · have z (i : ℕ) : (layer ϖ i _ ((H.T (3 * i)).act a).graph).comap .inr = ⊥ :=
      bot_unique ((Lin.Sub.comap_mono _ (inf_le_left.trans (down_le (H.stable (IsKernel.graph (Set.mem_univ a)).formula _) _))).trans Op.graph_inr.le)
    rw [com]; simp [z, P]
  · rw [Lin.Sub.ker, show ⊥ = P (ι := Unit) fun _ => ⊥ by simp [P], com]
    refine Λ.lim_mono (.of_forall fun i => (ψ i).mono fun v m => ?_)
    simpa [Laurent.unit_fun_eq, mem_graph.1 (down_le (H.stable (IsKernel.graph (Set.mem_univ ϖ)).formula _) _ m.1)] using mem_tors.1 m.2 (.inl ())
  · have := tendsto_nhds_unique (gen (IsKernel.tors (ι := Unit) (ϖ := ϖ) (n := 1)).formula)
      ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_id.const_mul_atTop' three_pos)).congr' ((eventually_gt_atTop 0).mono fun i _ =>
        inv_eq_of_mul_eq_one_right ((H.rk_tors (ι := Unit) (show 1 ≤ 3 * i by omega)).trans (by simp)))).mono_left u)
    simp [rk_tors_one, e, ← Op.rk_range] at this

end SteinbergForms.Absolute.Valued
