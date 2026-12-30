import Gln.GaussianModel.RationalPoints.Height.NearlyExactPoints
import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.Defs
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.RankPreservation

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Lin.Sub Herm
variable {k : Type} [Field k] {L : Lin} [World L] [Module k L.M] [Scalars k L] {ι κ σ X : Type} [Finite ι] [Finite κ] [Fintype σ] [Variety k X]
  {I : Type*} {𝒰 : Ultrafilter I}

theorem exists_ultralimit {f : I → ℝ} {a b : ℝ} (h : ∀ᶠ i in 𝒰, f i ∈ Set.Icc a b) : ∃ c, Tendsto f 𝒰 (𝓝 c) :=
  (isCompact_Icc.ultrafilter_le_nhds (𝒰.map f) (le_principal_iff.2 h)).imp fun _ => And.right

theorem abs_h0_h1_sub_le_loss {A' A : L.Sub ι} {B' B : L.Sub κ} {f : Matrix κ ι k} (a : IsSubbundlePair A' A) (b : IsSubbundlePair B' B) (e : B = A.scalarMap₂ f) (e' : A' = A ⊓ B'.scalarComap f)
    (w : ℝ) : |h0 B' B w - h0 A' A w| ≤ loss f A ∧ |h1 B' B w - h1 A' A w| ≤ loss f A := by
  have q : A'.scalarMap₂ f = B' := by rw [e', scalarMap_inf_scalarComap, ← e, inf_eq_right.2 b.3]
  have z {V} (l : A' ≤ V) (l' : V ≤ A) : V ⊓ scalarKer f = A ⊓ scalarKer f :=
    le_antisymm (inf_le_inf_right _ l') (le_inf (le_trans (e' ▸ inf_le_inf_left _ (scalarComap_mono f bot_le)) l) inf_le_right)
  have r {V} (l : A' ≤ V) (l' : V ≤ A) : rk (V.scalarMap₂ f) - rk B' = rk V - rk A' := by
    linarith [z l l' ▸ rk_kexact f V, q ▸ z le_rfl a.3 ▸ rk_kexact f A']
  have p : h0 A' A w ≤ h0 B' B w := h0_le a fun V v l l' => by
    have le := q ▸ scalarMap₂_mono f l
    have := ht_kfibre f v b.1
    rw [sup_eq_left.2 le, le_antisymm (e' ▸ inf_le_inf_right _ l') (le_inf l (scalarMap_le_iff_le_scalarComap.1 q.le))] at this
    linarith [r l l' ▸ le_h0 b (Bdl.kmap v) le (e ▸ scalarMap₂_mono f l') w]
  have p' : h1 B' B w ≤ h1 A' A w := h1_le b fun V v l l' => by
    have le : A' ≤ A ⊓ V.scalarComap f := e' ▸ inf_le_inf_left _ (scalarComap_mono f l)
    have s := r le inf_le_left; have t := ht_kfibre f a.2 v
    rw [scalarMap_inf_scalarComap, ← e, inf_eq_right.2 l'] at s; rw [← e, sup_eq_left.2 l'] at t
    have u : rk B - rk V = rk A - rk (A ⊓ V.scalarComap f) := by linarith [e ▸ r a.3 le_rfl]
    linarith [u ▸ le_h1 a (Bdl.inf a.2 (Bdl.kcomap v)) le inf_le_left w]
  have s := h0_sub_h1 A' A w; have t := loss_nonneg f a.1
  rw [← r a.3 le_rfl, ← e] at s; rw [loss, z le_rfl a.3, q] at t
  rw [loss, ← e, abs_of_nonneg (sub_nonneg.2 p), abs_of_nonpos (sub_nonpos.2 p')]
  constructor <;> linarith [h0_sub_h1 B' B w]

theorem convex_bounded {f : ℕ → ℝ} {C : ℝ} (h : ∀ m, 2 * f (m + 1) ≤ f m + f (m + 2)) (b : ∀ m, f m ≤ C) : f 1 ≤ f 0 := by
  have i m : f 1 - f 0 ≤ f (m + 1) - f m ∧ f 0 + m * (f 1 - f 0) ≤ f m := by
    induction m with
    | zero => simp
    | succ m ih => push_cast; constructor <;> linarith [h m, ih.1, ih.2]
  by_contra! l
  obtain ⟨m, p⟩ := exists_lt_nsmul (sub_pos.2 l) (C - f 0)
  linarith [nsmul_eq_mul m (f 1 - f 0), (i m).2, b m]

variable [Ground k]

theorem LPoint.In.isSubbundlePair_bot_top₃ {R : LPoint X L} (h : R.In Bdl) (A : QuotientVectorBundle X) : IsSubbundlePair (R A.bot) (R A.top) := ⟨h.mem _, h.mem _, R.mono A.bot_bundle A.top_bundle A.le⟩

structure Counts (𝒰 : Ultrafilter I) (R : I → LPoint X L) (w : ℝ) where
  sequenceInBundles (i) : (R i).In Bdl
  (g₀ g₁ : Vect X → ℝ)
  tendsto₀ (A : QuotientVectorBundle X) : Tendsto (fun i => h0 (R i A.bot) (R i A.top) w) 𝒰 (𝓝 (g₀ A.cls))
  tendsto₁ (A : QuotientVectorBundle X) : Tendsto (fun i => h1 (R i A.bot) (R i A.top) w) 𝒰 (𝓝 (g₁ A.cls))

theorem NearExact.counts {R : I → LPoint X L} {e : I → ℝ} (h : NearExact R e) (z : Tendsto e 𝒰 (𝓝 0))
    (b : ∀ {ι : Type} [Finite ι] (E : X → Submodule k (ι → k)), ∃ B, ∀ᶠ i in 𝒰, ht (R i E) ≤ B) (w : ℝ) : Nonempty (Counts 𝒰 R w) := by
  have s i := (h.bdl i).isSubbundlePair_bot_top₃
  have r {ι : Type} [Finite ι] {V V' : L.Sub ι} (l : V' ≤ V) : |w * (rk V - rk V')| ≤ |w| * Nat.card ι := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (rk_mono l))]; gcongr; linarith [rk_le_card V, rk_nonneg V']
  choose g₀ t₀ using fun A : QuotientVectorBundle X => (b A.bot).elim fun B b => exists_ultralimit (b := B + |w| * Nat.card A.ι) <| b.mono fun i b =>
    ⟨h0_nonneg (s i A) w, h0_le (s i A) fun V v l _ => by linarith [ht_nonneg v, (abs_le.1 (r l)).2]⟩
  choose g₁ t₁ using fun A : QuotientVectorBundle X => (b A.top).elim fun B b => exists_ultralimit (b := B + |w| * Nat.card A.ι) <| b.mono fun i b =>
    ⟨h1_nonneg (s i A) w, h1_le (s i A) fun V v _ l => by linarith [ht_nonneg v, (abs_le.1 (r l)).1]⟩
  have (A B : QuotientVectorBundle X) f (c : A.Covers B f) : g₀ A = g₀ B ∧ g₁ A = g₁ B :=
    have n i := abs_h0_h1_sub_le_loss (s i A) (s i B) ((R i).image f A.top_bundle B.top_bundle c.top) ((R i).inter f A.top_bundle B.bot_bundle A.bot_bundle c.bot) w
    have t := h.tendsto z f A.top_bundle B.top_bundle c.top
    ⟨(sub_eq_zero.1 (tendsto_nhds_unique ((t₀ B).sub (t₀ A)) (squeeze_zero_norm (fun i => (n i).1) t))).symm,
      (sub_eq_zero.1 (tendsto_nhds_unique ((t₁ B).sub (t₁ A)) (squeeze_zero_norm (fun i => (n i).2) t))).symm⟩
  exact ⟨h.bdl, Vect.lift g₀ fun A B f c => (this A B f c).1, Vect.lift g₁ fun A B f c => (this A B f c).2, t₀, t₁⟩

namespace Counts
section
variable {R : I → LPoint X L} {w : ℝ} (g : Counts 𝒰 R w) {x y z : Vect X}

theorem nonneg : ∀ x, 0 ≤ g.g₀ x ∧ 0 ≤ g.g₁ x := Vect.ind fun A =>
  ⟨ge_of_tendsto' (g.tendsto₀ A) fun i => h0_nonneg ((g.sequenceInBundles i).isSubbundlePair_bot_top₃ A) w, ge_of_tendsto' (g.tendsto₁ A) fun i => h1_nonneg ((g.sequenceInBundles i).isSubbundlePair_bot_top₃ A) w⟩

theorem exact (h : Vect.Exact x y z) : (g.g₀ x ≤ g.g₀ y ∧ g.g₀ y ≤ g.g₀ x + g.g₀ z) ∧ g.g₁ z ≤ g.g₁ y ∧ g.g₁ y ≤ g.g₁ x + g.g₁ z := by
  obtain ⟨a, b, c, l, l'⟩ := h
  have s i := (g.sequenceInBundles i).isSubbundlePair_bot_top₃ ⟨b, a, l⟩; have t i := (g.sequenceInBundles i).isSubbundlePair_bot_top₃ ⟨c, b, l'⟩
  exact ⟨⟨le_of_tendsto_of_tendsto' (g.tendsto₀ _) (g.tendsto₀ _) fun i => h0_sub_le (s i) (t i) w,
    le_of_tendsto_of_tendsto' (g.tendsto₀ _) ((g.tendsto₀ _).add (g.tendsto₀ _)) fun i => h0_subadd (s i) (t i) w⟩,
    le_of_tendsto_of_tendsto' (g.tendsto₁ _) (g.tendsto₁ _) fun i => h1_quot_le (s i) (t i) w,
    le_of_tendsto_of_tendsto' (g.tendsto₁ _) ((g.tendsto₁ _).add (g.tendsto₁ _)) fun i => h1_subadd (s i) (t i) w⟩

theorem add : ∀ x y, g.g₀ (x + y) = g.g₀ x + g.g₀ y ∧ g.g₁ (x + y) = g.g₁ x + g.g₁ y := Vect.ind fun A => Vect.ind fun B => by
  have s i := (g.sequenceInBundles i).isSubbundlePair_bot_top₃
  refine ⟨tendsto_nhds_unique (g.tendsto₀ (A.add B)) (((g.tendsto₀ A).add (g.tendsto₀ B)).congr fun i => ?_),
    tendsto_nhds_unique (g.tendsto₁ (A.add B)) (((g.tendsto₁ A).add (g.tendsto₁ B)).congr fun i => ?_)⟩ <;>
  simp only [(R i).apply_submoduleDirectSum_eq_prod A.top_bundle B.top_bundle, (R i).apply_submoduleDirectSum_eq_prod A.bot_bundle B.bot_bundle, h0_prod (s i A) (s i B), h1_prod (s i A) (s i B)]

theorem mul₀ (n : ℕ) (x) : g.g₀ (n * x) = n * g.g₀ x := by simpa using map_nsmul (AddMonoidHom.mk' g.g₀ fun x y => (g.add x y).1) n x
theorem mul₁ (n : ℕ) (x) : g.g₁ (n * x) = n * g.g₁ x := by simpa using map_nsmul (AddMonoidHom.mk' g.g₁ fun x y => (g.add x y).2) n x

end

variable {R : I → LPoint (σ → M k) L} {w : ℝ} (g : Counts 𝒰 R w)

theorem add_square (N : Herm σ) (a) : g.g₀ (.L k N) ≤ g.g₀ (.L k (N + square a)) ∧ g.g₁ (.L k (N + square a)) ≤ g.g₁ (.L k N) := by
  have h N m := g.exact (Vect.exact_pencil (k := k) N a m)
  have e₀ := g.mul₀ 2; have e₁ := g.mul₁ 2
  simp only [Nat.cast_ofNat] at e₀ e₁; simp only [e₀, e₁] at h
  constructor
  · simpa using convex_bounded (f := fun m => g.g₀ (.L k (N + square a - m • square a)))
      (fun m => (h _ 1).1.2.trans_eq (by rw [add_comm]; congr 3 <;> module)) fun m => (h _ m).1.1
  · simpa using convex_bounded (f := fun m => g.g₁ (.L k (N + m • square a))) (fun m => (h _ 1).2.2.trans_eq (by congr 3 <;> module)) fun m => (h _ m).2.1

end Counts
end GaussianFoundations.Points
