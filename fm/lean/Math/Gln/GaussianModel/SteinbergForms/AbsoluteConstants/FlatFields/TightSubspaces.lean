import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.TightLattices
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace SteinbergForms.Absolute.Flat
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] {ι κ : Type} [Finite ι] [Finite κ] {k : SubField K} {H : Set Site}

namespace Window
variable [ValuedField K] {W : Window k H} {A A' : K.Sub ι} {B : K.Sub κ} {Y Z : K.Mod ι}

structure Sharp (W : Window k H) (A : K.Sub ι) : Prop where
  off : On Hᶜ A
  tight (n) : W.Tight (trunc n A)

theorem trunc_eq (n : ℕ) (A : K.Sub ι) : trunc n A = sub A ⊓ ball (-n) ⊔ ball n := by
  rw [trunc, inf_comm, sup_inf_assoc_of_le _ (ball_le_ball (by simp)), sup_comm]

theorem len_trunc_le {n : ℕ} (a : ball n ≤ Z) (b : sub A' ⊓ ball (-n) ≤ Z) : len (trunc n A) Z ≤ 2 * n * exc A A' := by
  rw [trunc_eq, len_sup_of_le a]
  simpa [← twist_lat] using len_le_mul_excess (t := 2 * n) (Y := sub A ⊓ ball (-n)) (A := A') (Z := Z) (by positivity)
    (by grw [inf_le_right]; simpa [two_mul]) (by order)

variable [IsConst k]

theorem tight_ball (n : ℕ) : W.Tight (ball n : K.Mod ι) := ⟨_, by simpa using W.fits_ball ι n⟩

theorem tight_ball_neg (n : ℕ) : W.Tight (ball (-n) : K.Mod ι) := ⟨_, by simpa using W.fits_ball ι (-n)⟩

namespace Sharp

theorem const (a : k A) (o : On Hᶜ A) : W.Sharp A := ⟨o, fun n => ⟨_, fits_const a o n⟩⟩

theorem cut (h : W.Sharp A) (y : W.Tight Y) (z : W.Tight Z) : W.Tight (sub A ⊓ Y ⊔ Z) := by
  obtain ⟨n, ⟨a, b⟩, c, -⟩ := (tendsto_natCast_atTop_atTop.eventually (y.isLat.eventually.and z.isLat.eventually)).exists
  push_cast at a b c
  have := ((h.tight n).inf y).sup z
  rwa [trunc, inf_assoc, inf_eq_right.2 (inf_le_of_right_le b), sup_inf_assoc_of_le _ a, sup_assoc, sup_eq_right.2 (le_sup_of_le_right c)] at this

protected theorem prod (a : W.Sharp A) (b : W.Sharp B) : W.Sharp (A.prod B) :=
  ⟨(On _).prod a.off b.off, fun n => by simpa [trunc, Lin.Sub.prod_inf, Lin.Sub.prod_sup] using (a.tight n).prod (b.tight n)⟩

protected theorem map (h : W.Sharp A) (f : Mat ι κ) : W.Sharp (A.map f) := by
  have o : On Hᶜ (A.map f) := (On _).map h.off
  refine ⟨o, fun n => .of_tendsto (isLat_trunc o n) (.of_forall fun m => ((h.tight m).map f (tight_ball n)).inf (tight_ball_neg n)) ?_⟩
  have t := (((continuous_rk.tendsto _).comp ((tendsto_lead_red ((lat A).map f)).comp
    (tendsto_atTop_add_const_right _ (-n : ℝ) tendsto_natCast_atTop_atTop))).const_sub (rk (A.map f))).const_mul (2 * n : ℝ)
  rw [red.rk_eq, Hom.map_map, span_lat, sub_self, mul_zero] at t
  refine squeeze_zero' (.of_forall fun _ => add_nonneg (len_nonneg ..) (len_nonneg ..)) ((eventually_ge_atTop n).mono fun m l => ?_) t
  have le : ((trunc m A).map f ⊔ ball n) ⊓ ball (-n) ≤ trunc n (A.map f) := by
    refine le_inf inf_le_right (inf_le_of_left_le (sup_le ?_ le_sup_left))
    grw [trunc, inf_le_right, Lin.Sub.map_sup, map_ball_le, Hom.map_map, ball_le_ball (Nat.cast_le.2 l)]
  obtain ⟨B, b, e⟩ := exists_lat_le_lead (m + -n) ((lat A).map f)
  rw [len_of_le le, add_zero]
  refine (len_trunc_le (A' := B) (le_inf le_sup_right (ball_le_ball (by simp))) (inf_le_inf_right _ le_rfl |>.trans (le_inf (le_sup_of_le_left ?_) inf_le_right))).trans_eq ?_
  · have := (twist (-m)).mono b
    rw [twist_twist, neg_add_cancel_left, Hom.map_map, twist_lat, twist_lat] at this
    grw [this, trunc_eq, ← le_sup_left]
  · rw [excess_of_ge₂ (by simpa using span.mono b), ← red.rk_eq B, e]; rfl

theorem inf_ker (h : W.Sharp A) (f : Mat ι κ) : W.Sharp (A ⊓ Lin.Sub.ker f) := by
  have o : On Hᶜ (A ⊓ Lin.Sub.ker f) := (On _).inf h.off ((On _).comap (On _).bot)
  refine ⟨o, fun n => .of_tendsto (isLat_trunc o n)
    (.of_forall fun m => ((h.cut (tight_ball_neg n) (tight_ball m)).comap f (tight_ball m)).sup (tight_ball n)) ?_⟩
  have w : twist (-n) (lat A) ≲ twist n (lat A) := by simp
  have t := tendsto_len_inf_ball _ _ (w.map f)
  refine squeeze_zero' (.of_forall fun _ => add_nonneg (len_nonneg ..) (len_nonneg ..)) ((eventually_ge_atTop n).mono fun m le => ?_)
    (t.comp tendsto_natCast_atTop_atTop)
  have b : (ball m : K.Mod ι) ≤ ball n := ball_le_ball (Nat.cast_le.2 le)
  have e : trunc n (A ⊓ Lin.Sub.ker f) = twist (-n) (lat A) ⊓ Lin.Sub.ker f ⊔ ball n := by simp [trunc_eq, twist_lat, inf_right_comm]
  have l : twist n (lat A) ≤ twist (-n) (lat A) := twist_le_twist (by simp) le_rfl
  have l' : twist n (lat A) ≤ ball n := by simp [twist_lat]
  rw [e, ← twist_lat, Function.comp_apply]
  generalize twist (-n) (lat A) = Y, twist n (lat A) = Z at *
  have z : Lin.Sub.ker f ≤ (ball m : K.Mod κ).comap f := Lin.Sub.comap_mono f bot_le
  rw [len_of_le (Y := _ ⊓ Lin.Sub.ker f ⊔ _) (by order), zero_add, sup_comm Y, sup_inf_assoc_of_le _ (ball_le_comap f m), ← map_inf_comap,
    len_map f _ _ ((inf_le_left.trans_within w).map f), Lin.Sub.comap_map, ← len_inf_of_le (Z := Z ⊔ _) (inf_le_left (a := Y)), sup_inf_assoc_of_le _ l]
  have v : Y ⊓ (ball m).comap f ≲ Z ⊔ Lin.Sub.ker f ⊓ Y := w.mono inf_le_left le_sup_left
  exact (len_mono (by order) (by order) (v.sup_sup .rfl)).trans (len_sup_right _ _ (ball n) v)

protected theorem comap (h : W.Sharp B) (f : Mat ι κ) : W.Sharp (B.comap f) := by
  convert (((const (A := (⊤ : K.Sub ι)) k.top (by simp)).prod h).inf_ker (f.comp .fst - .snd)).map .fst
  ext; rw [mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero]

protected theorem inf (h : W.Sharp A) (h' : W.Sharp A') : W.Sharp (A ⊓ A') := by
  convert (h.prod h').comap (.pair 1 1 : Mat ι (ι ⊕ ι)); ext; simp

theorem of_tendsto {X : ℕ → K.Sub ι} (h : ∀ m, W.Sharp (X m)) (t : Tendsto X atTop (𝓝 A)) : W.Sharp A := by
  have o := On.of_tendsto t (.of_forall fun m => (h m).off)
  have l (n) (A B : K.Sub ι) := len_trunc_le (A := A) (A' := B) (n := n) (Z := trunc n B) (by simp [trunc_eq]) (by simp [trunc_eq])
  refine ⟨o, fun n => .of_tendsto (isLat_trunc o n) (.of_forall fun m => (h m).tight n) <| squeeze_zero (fun _ => add_nonneg (len_nonneg ..) (len_nonneg ..))
    (fun m => ?_) (by simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.1 t).const_mul (2 * n : ℝ))⟩
  grw [l, l, dist_eq_excess_add_excess]; linarith

end Sharp

variable (W) in
def field : SubField K where
  Mem A := ∃ T : Set Site, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s ∉ H) → W.Sharp (perm g A)
  top := ⟨∅, Set.countable_empty, fun _ _ => .const (k.perm_mem _ k.top) (by simp)⟩
  inf := fun ⟨_, s, a⟩ ⟨_, t, b⟩ => ⟨_, s.union t, fun g h => by simpa using (a g fun _ m => h _ (.inl m)).inf (b g fun _ m => h _ (.inr m))⟩
  map := fun ⟨_, s, a⟩ => ⟨_, s, fun g h => by simpa using (a g h).map _⟩
  comap := fun ⟨_, s, a⟩ => ⟨_, s, fun g h => by simpa using (a g h).comap _⟩
  closed _ _ := IsSeqClosed.isClosed fun X A h t => by
    choose T c a using h
    exact ⟨_, Set.countable_iUnion c, fun g h => .of_tendsto (fun n => a n g fun _ m => h _ (Set.mem_iUnion_of_mem n m)) (((perm g).continuous.tendsto _).comp t)⟩
  perm_mem g _ := fun ⟨_, s, a⟩ => ⟨_, s.image g, fun σ h => by rw [← perm_mul]; exact a _ fun _ m => h _ ⟨_, m, rfl⟩⟩

theorem sharp (good : ∀ A, Slow k A → On Hᶜ A → W.Good A) (m : slowField k A) (o : On Hᶜ A) : W.Sharp A := by
  have mem {ι : Type} [Finite ι] {A : K.Sub ι} (h : ∀ g, On Hᶜ (perm g A) → W.Sharp (perm g A)) : W.field A :=
    have ⟨T, c, o⟩ := exists_on A; ⟨T, c, fun g d => h g (On.mono (On.image o g) (Set.image_subset_iff.2 d))⟩
  obtain ⟨T, c, h⟩ := (sInf_le ⟨fun _ _ _ a => mem fun g => .const (k.perm_mem g a),
    fun _ a => mem fun g o => ⟨o, (good _ (a.perm g) o).tight o⟩⟩ : slowField k ≤ W.field) m
  obtain ⟨S, l, cS, fix⟩ := o
  obtain ⟨g, f, d⟩ := exists_perm_disjoint cS c W.countable (Set.subset_compl_iff_disjoint_left.1 l)
  exact fix g f ▸ h g fun _ m => d.notMem_of_mem_right ⟨_, m, rfl⟩

end Window

variable [ValuedField K]

theorem lat_graph {a : K.Map ι κ} (h : a.act (ball 0) ≤ ball 0) : (lat a.graph).map .fst = ball 0 ∧ (lat a.graph).map .snd = a.act (ball 0) := by
  have e (x y) : Sum.elim x y ∈ lat a.graph ↔ x ∈ (ball 0 : K.Mod ι) ∧ sub.onMap a x = y := by
    have := @h y
    rw [lat, ← ball_prod, show sub a.graph = (sub.onMap a).graph by simp]; simp only [mem_act] at this; simp [Lin.Map.mem_graph, -ball_prod]; grind
  constructor <;> ext
  · rw [mem_map_fst]; simp [Lin.Sub.Rel, e]
  · rw [mem_map_snd, mem_act]; simp [Lin.Sub.Rel, e]

theorem Window.Sharp.tight_ball [IsConst k] {W : Window k H} {θ : ℝ} (h : W.Sharp (scalarRel θ : K.Sub (ι ⊕ ι))) (p : 0 ≤ θ) : W.Tight (ball θ : K.Mod ι) := by
  obtain ⟨n, l⟩ := exists_nat_ge θ
  have e := (lat_graph (a := (scalarMap θ : K.Map ι ι)) (by simpa using ball_le_ball p)).2
  rw [graph_scalarMap, lat] at e
  simpa [Lin.Sub.map_sup, e, l] using (h.cut (Window.tight_ball 0) (Window.tight_ball n)).map .snd (Window.tight_ball n)

end SteinbergForms.Absolute.Flat
