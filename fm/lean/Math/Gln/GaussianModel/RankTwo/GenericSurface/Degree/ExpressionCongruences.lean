import Gln.GaussianModel.RankTwo.GenericSurface.Degree.LetterCongruences
import Gln.GaussianModel.RankTwo.GenericSurface.Degree.LiouvilleInequality

noncomputable section
namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Lattices Filter Topology Real Finset Lin.Sub
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {B : G} {P Q : Problem} {r δ ε : ℝ}

theorem dist_red_relImage {K : L.Sub (κ ⊕ ι)} (n : Neutral K) (A : L.Sub κ) : dist ((red V K).relImage (red V A)) (red V (K.relImage A)) ≤
    (rk (red V A ⊓ red V (K.map .fst)) - rk (A ⊓ K.map .fst)) + (rk (red V A ⊓ red V (K.comap .inl)) - rk (A ⊓ K.comap .inl)) := by
  have e {L : Lin} [Ranked L] (A : L.Sub κ) (K : L.Sub (κ ⊕ ι)) : rk (A.comap .fst ⊓ K) = rk (A ⊓ K.map .fst) + rk (K.comap .inr) := by
    rw [← rk_map_fst_add, inf_comm, map_inf_comap, inf_comm A]; congr 2; ext; simp
  have : exc ((red V K).relImage (red V A)) (red V (K.relImage A)) ≤ exc ((red V A).comap .fst ⊓ red V K) (red V (A.comap .fst ⊓ K)) :=
    (excess_mono₃ le_rfl ((red V).map_le _ .snd)).trans (excess_map_le₃ ..)
  rw [excess_of_ge₂ (((red V).inf_le _ K).trans (inf_le_inf_right _ ((red V).comap_le A .fst))), Spec.rk_eq, e, e] at this
  simp only [dist_eq_two_mul_excess, Spec.rk_eq, rk_relImage, ← red_map _ n, ← red_comap _ n] at this ⊢
  linarith

structure Family (Y : Rules W) (ι : Type) [Finite ι] where
  limits : Y.HasLimits
  α : Type
  [fintype : Fintype α]
  p : α → Equiv.Perm Site
  x : α → Letter
  K : L.Sub ((Σ _ : α, Unit) ⊕ ι)
  neutral : Neutral K

namespace Family
attribute [instance] fintype
variable {Y : Rules W} (f : Family Y ι)

def block (P : Problem) : L.Sub (Σ _ : f.α, Unit) := blockOf (Y.letter P) f.p f.x

def val (P : Problem) : L.Sub ι := f.K.relImage (f.block P)

def test (j : Bool) : L.Sub (Σ _ : f.α, Unit) := bif j then f.K.map .fst else f.K.comap .inl

theorem neutral_test (j) : Neutral (f.test j) := j.rec (Neutral.comap f.neutral) (Neutral.map f.neutral)

def limit (j : Bool) : ℝ := (f.limits.tests f.p f.x (f.neutral_test j)).choose

theorem tendsto_test (j B) : Tendsto (fun P => rk (f.block P ⊓ f.test j)) (genericLimit B) (𝓝 (f.limit j)) :=
  (f.limits.tests f.p f.x (f.neutral_test j)).choose_spec B

def corank : ℝ := Nat.card ι - (f.limit true - f.limit false + rk (f.K.comap .inr))

structure Good (δ : ℝ) (P : Problem) : Prop where
  ex (a) : Y.ex ((f.x a).problem P) ≤ Y.least (f.x a) + δ
  test (j) : |rk (f.block P ⊓ f.test j) - f.limit j| ≤ δ

def Cong (V : L.Div) (δ : ℝ) (P Q : Problem) : Prop := ∀ a, Congruent W V δ ((f.x a).problem P) ((f.x a).problem Q)

theorem Good.corank {f : Family Y ι} (g : f.Good δ P) : |Nat.card ι - rk (f.val P) - f.corank| ≤ 2 * δ := by
  have a := g.test true
  have b := g.test false
  simp only [val, rk_relImage, Family.corank, Family.test, cond] at *; grind

theorem Good.mono {f : Family Y ι} (g : f.Good δ P) (l : δ ≤ ε) : f.Good ε P := ⟨fun a => by grw [g.ex, l], fun j => (g.test j).trans l⟩

theorem eventually_good (B) (o : 0 < δ) : ∀ᶠ l in farLegs, ∀ᶠ ζ in atTop, f.Good δ (onLine B l ζ) :=
  eventually_bind.1 <| show ∀ᶠ P in genericLimit B, f.Good δ P by
    filter_upwards [eventually_all.2 fun a => (f.limits.ex B (f.x a)).eventually_le_const (lt_add_of_pos_right _ o),
      eventually_all.2 fun j => f.tendsto_test j B (Metric.closedBall_mem_nhds _ o)] with P using .mk

theorem block_mem_class (P) : Bdl (f.block P) := Bdl.sigma fun _ => (subbundle_perm_iff _).2 (Y.bdl _)

theorem val_mem_class (P) : Bdl (f.val P) := Bdl.relImage f.neutral.1 (f.block_mem_class P)

theorem ht_block {l : f.α → ℝ} (h : ∀ a, ((f.x a).problem P).Size (l a)) : ht (f.block P) ≤ ∑ a, Y.C * l a :=
  (ht_sigma fun _ => (subbundle_perm_iff _).2 (Y.bdl _)).trans_le (sum_le_sum fun a _ => (ht_perm _ (Y.bdl _)).trans_le (Y.ht_le (h a)))

theorem exists_sites : ∃ S : Set Site, S.Countable ∧ ∀ P, On S (f.val P) := by
  obtain ⟨S, c, h⟩ := Sited.exists_fixed f.K
  exact ⟨S ∪ ⋃ a, f.p a '' Y.sites, c.union (Set.countable_iUnion fun _ => Y.countable.image _), fun P => Class.relImage _ ⟨S, by simp, c, h⟩
    (Class.sigma _ fun a => On.mono (On.image (Y.on _) _) (Set.subset_union_of_subset_right (Set.subset_iUnion (f.p · '' _) a) _))⟩

theorem continuous (o : 0 < ε) : ∀ᶠ u in 𝓝 1, ∀ B s w, dist (f.val ⟨B, s, w, 0⟩) (f.val ⟨u * B, s, w, 0⟩) ≤ ε := by
  obtain ⟨δ, l, p⟩ := ((show ∀ᶠ δ in 𝓝[>] 0, ∑ _ : f.α, √(Y.C * δ) ≤ ε from eventually_small).and self_mem_nhdsWithin).exists
  obtain ⟨h, H, k⟩ := ((eventually_all.2 fun a => near_basis (f.x a) p).and self_mem_nhdsWithin).exists
  filter_upwards [nhds_one_basis.mem_of_mem k] with u m B s w
  grw [val, val, dist_relImage, dist_self, zero_add, block, block, dist_sigma, ← l]
  gcongr with a
  exact (Emb.dist_eq ..).trans_le (le_sqrt_of_sq_le (Y.dist_near (H a B u s w m)))

theorem least_le (x : Letter) (z : P.α = 0) : Y.least x ≤ Y.ex (x.problem P) :=
  ciInf_le (f := fun P : {P : Problem // P.α = 0} => Y.ex (x.problem P.1)) ⟨0, Set.forall_mem_range.2 fun _ => Y.ex_nonneg _⟩ ⟨P, z⟩

theorem distAt_val (m : PosDiv V) (P Q) : distAt V (f.val P) (f.val Q) ≤ dist (red V (f.block P)) (red V (f.block Q)) +
    ∑ j, (rk (red V (f.block P) ⊓ red V (f.test j)) - rk (f.block P ⊓ f.test j) + (rk (red V (f.block Q) ⊓ red V (f.test j)) - rk (f.block Q ⊓ f.test j))) := by
  grw [distAt_eq m, dist_triangle4 (red V (f.val P)) ((red V f.K).relImage (red V (f.block P))) ((red V f.K).relImage (red V (f.block Q))), dist_relImage,
    dist_self, val, val, dist_comm (red V (f.K.relImage _)), dist_red_relImage f.neutral, dist_red_relImage f.neutral]
  simp only [Fintype.sum_bool, test, cond]; linarith

theorem transfer (o : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ B r, ∀ᶠ x in mostly W, ∀ B' s w, f.Good δ ⟨B, r * x.t, x.t, 0⟩ →
    f.Cong x.V δ ⟨B, r * x.t, x.t, 0⟩ ⟨B', s, w, 0⟩ → f.Good ε ⟨B', s, w, 0⟩ ∧ distAt x.V (f.val ⟨B, r * x.t, x.t, 0⟩) (f.val ⟨B', s, w, 0⟩) ≤ ε := by
  obtain ⟨ξ, ξ0, least⟩ := f.limits.le f.α (ε / 4) (by positivity)
  filter_upwards [self_mem_nhdsWithin, show ∀ᶠ δ in 𝓝[>] 0, (2 + Y.C) * δ ≤ ξ from eventually_small, show ∀ᶠ δ in 𝓝[>] 0, (2 + Y.C) * δ ≤ ε from eventually_small,
    show ∀ᶠ δ in 𝓝[>] 0, 2 * δ + ∑ _ : f.α, √((2 * Y.C + 3) * δ) ≤ ε / 8 from eventually_small] with δ (δ0 : 0 < δ) small small' tiny B r
  choose l size using fun a => exists_size (f.x a) B r
  have defect a := mostly_le (f := fun x : Depth W => Y.defect x.V ((f.x a).problem ⟨B, r * x.t, x.t, 0⟩)) (Y.C * l a) δ0 fun t J _ V m d =>
    (Y.sum_defect _ V (size a t) (fun j _ => m j) (d.set_pairwise _)).trans (mul_assoc ..).ge
  have loss j := mostly_le (f := fun x : Depth W => dist (f.block ⟨B, r * x.t, x.t, 0⟩) (f.test j) - distAt x.V (f.block ⟨B, r * x.t, x.t, 0⟩) (f.test j))
    (2 * ∑ a, Y.C * l a) δ0 fun t J _ V m d => by
      dsimp only
      grw [sum_distAt_liouville (fun j _ => (m j).nonneg) (d.set_pairwise _) (f.block_mem_class _) (f.neutral_test j).1, f.ht_block (size · t), (f.neutral_test j).2]
      simp [mul_assoc, sum_mul]
  filter_upwards [eventually_all.2 defect, eventually_all.2 loss] with ⟨t, V, m⟩ defect loss B' s w g c
  have inf a := least_le (Y := Y) (P := ⟨B', s, w, 0⟩) (f.x a) rfl
  replace least j := least f.p f.x _ _ ⟨B', s, w, 0⟩ (f.neutral_test j) (f.tendsto_test j 1) rfl
  dsimp only at defect loss g c ⊢
  generalize (⟨B', s, w, 0⟩ : Problem) = Q, (⟨B, r * t, t, 0⟩ : Problem) = P at *
  have loc a := (Y.local_le m (c a)).trans (add_le_add (add_le_add (g.ex a) (defect a)) le_rfl)
  have ex a : Y.ex ((f.x a).problem Q) ≤ Y.least (f.x a) + (2 + Y.C) * δ := by linarith [loc a, Y.defect_nonneg V ((f.x a).problem Q)]
  replace least j : _ ≤ rk (f.block Q ⊓ _) + _ := least j fun a => by grw [ex, small]
  have near : dist (red V (f.block P)) (red V (f.block Q)) ≤ ε / 8 - 2 * δ := by
    grw [← distAt_eq m.1, block, block, distAt_sigma m.1, ← tiny, add_sub_cancel_left]
    gcongr with a
    rw [distAt_perm]; exact le_sqrt_of_sq_le ((Y.dist_congruent m (c a)).trans (by linarith [loc a, inf a, defect a]))
  have first j : rk (red V (f.block P) ⊓ red V (f.test j)) ≤ rk (f.block P ⊓ f.test j) + δ := by rw [rk_inf_red m.1]; linarith [loss j]
  have second j : rk (red V (f.block Q) ⊓ red V (f.test j)) ≤ f.limit j + ε / 8 := by
    grw [rk_le_rk_add_excess _ (red V (f.block P) ⊓ red V (f.test j)), excess_inf_right_le, excess_le_dist₂, dist_comm, near, first]
    linarith [le_of_abs_le (g.test j)]
  refine ⟨⟨fun a => by grw [ex, small'], fun j => abs_le.2 ⟨by linarith [least j], ?_⟩⟩, ?_⟩
  · grw [← (red V).rk_eq, Lax.inf_le, second]; linarith
  grw [f.distAt_val m.1, Fintype.sum_bool]
  rw [Bool.forall_bool] at first second least
  linarith

end Family
end RankTwoForms.Degree
