import Gln.GaussianModel.Foundations.Ultralimits.SiteAction
import Gln.GaussianModel.QuaternionForms.Complements.Fields.SpectralParts.Growth

noncomputable section
namespace QuaternionForms.Text.Parts
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal Pointwise

variable {E : Type} [VField E] {X e : E} {s ε : ℝ} {g : 𝔖} {c a b d : ℕ → E} {n : ℕ} {f : Frame} {S : Set Site} {C : ℕ → Set Site}
  {α β : Type*} [MulAction 𝔖 α] [MulAction 𝔖 β] {z : α}

theorem exists_copy_lies [Nominal β] (l : Lies S z) (u : ¬S.Countable) (y : β) : ∃ g : 𝔖, g • z = z ∧ Lies S (g • y) := by
  classical
  obtain ⟨⟨A, a, c, l⟩, T, t, m⟩ := l.exists_countable, exists_lies y
  have j := Set.Infinite.natEmbedding (S \ A) fun h => u (h.countable.of_sdiff c)
  obtain ⟨k, i⟩ := Set.countable_iff_exists_injOn.1 t
  obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend (c.union t) (f := fun s => if s ∈ A then s else j (k s)) fun x p y q h => by
    have := (j (k x)).2; have := (j (k y)).2
    dsimp only at h; split_ifs at h
    exacts [h, by grind, by grind, i (by grind) (by grind) (j.injective (Subtype.ext h))]
  refine ⟨g, l.fixed fun s h => by simp [e, h], (m.image g).mono (image_subset_iff.2 fun s h => ?_)⟩
  rw [mem_preimage, e s (.inr h)]; split
  exacts [a ‹_›, (j _).2.1]

theorem exists_summand_lies (l : ∀ k < n, Lies S (c k)) (u : ¬S.Countable) (s : ℝ) : ∃ e, IsSummand (sums c n) s e ∧ Lies S e := by
  have P (k) (h : k ≤ n) : Lies S (prodTo c k) := by
    induction k with
    | zero => exact lies_one
    | succ k i => exact lies_mul (i (by omega)) (l k h)
  obtain ⟨_, m, b, a, t, rfl⟩ := exists_summand ((chain_sums c).basis n) s
  obtain ⟨g, G, h⟩ := exists_copy_lies (lies_pi.2 fun k : Iic n => P k k.2) u (m * b)
  have D {g : 𝔖} (G : (g • fun k : Iic n => prodTo c k) = fun k : Iic n => prodTo c k) : m ∣ᵥ g • m := by
    simpa [a, mem_lat] using map_mem_sums (u := 1) (g := g) (U := sums c n)
      (fun k l => by rw [one_mul, show g • prodTo c k = _ from congrFun G ⟨k, l⟩]; exact prodTo_mem l) (a ▸ self_mem_lat m)
  exact ⟨_, ⟨_, _, a.trans (le_antisymm (by simpa [mem_lat] using (D (inv_smul_eq_iff.2 G.symm)).smul g) (by simpa [mem_lat] using D G)),
    t.smul g, smul_mul' ..⟩, h⟩

theorem exists_disjoint_summands [VComplete E] (d : Pairwise (Disjoint on C)) (t : ∀ k, (C k).Countable) (l : ∀ k, Lies (range f ∪ C k) (c k))
    (i : X * X = X) (h : ∀ j, filled (fun k => c (k + j)) = img X) :
    ∃ (e : ℕ → E) (S : ℕ → Set Site), Pairwise (Disjoint on S) ∧ (∀ j, e j * e j = e j ∧ 0 ≤ v (e j) ∧ Lies (range f ∪ S j) (e j)) ∧ Converges e X := by
  obtain ⟨w, W⟩ := exists_sites_embedding (countable_iUnion t)
  let B (j n : ℕ) := (⋃ k < n, C (k + j)) ∪ range fun s => w (j, s)
  have (j : ℕ) : ∃ n e, (e * e = e ∧ 0 ≤ v e ∧ Lies (range f ∪ B j n) e) ∧ distInMeasureFromZero ((1 - e) * X - 0) ≤ 1 / (j + 1) ∧ distInMeasureFromZero ((1 - X) * e - 0) ≤ 1 / (j + 1) := by
    obtain ⟨N, r⟩ := (chain_sums fun k => c (k + j)).exists_fast
    choose e m L using fun n : ℕ => exists_summand_lies (c := fun k => c (k + j)) (n := N n) (S := range f ∪ B j (N n))
      (fun k p => (l _).mono (union_subset_union_right _ fun _ m => .inl (mem_biUnion p m)))
      (fun h => not_countable_univ ((h.preimage (w.injective.comp (Prod.mk_right_injective j))).mono fun s _ => .inr (.inr ⟨s, rfl⟩))) n
    obtain ⟨a, b⟩ := (r _ _ e m tendsto_natCast_atTop_atTop fun _ => le_rfl).converges (chain_sums _) i (h j)
    obtain ⟨n, k⟩ := (((tendstoM_iff_distInMeasureFromZero.1 a).eventually_le_const (j.one_div_pos_of_nat)).and
      ((tendstoM_iff_distInMeasureFromZero.1 b).eventually_le_const j.one_div_pos_of_nat)).exists
    exact ⟨_, _, ⟨(m n).idem, (m n).int, L n⟩, k⟩
  choose n e L a b using this
  let J (k : ℕ) : ℕ := k.rec 0 fun _ j => n j + j + 1
  have M : StrictMono J := strictMono_nat_of_lt_succ fun k => show _ < n (J k) + J k + 1 by omega
  have T := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp M.tendsto_atTop
  refine ⟨e ∘ J, fun k => B (J k) (n (J k)), (pairwise_disjoint_on _).2 fun j k p => ?_, fun _ => L _,
    tendstoM_iff_distInMeasureFromZero.2 (squeeze_zero (by simp) (fun _ => a _) T), tendstoM_iff_distInMeasureFromZero.2 (squeeze_zero (by simp) (fun _ => b _) T)⟩
  have : n (J j) + J j + 1 ≤ J k := M.monotone (a := j + 1) p
  simp only [B, disjoint_union_left, disjoint_union_right, disjoint_iUnion_left, disjoint_iUnion_right]
  refine ⟨fun _ _ => ⟨fun _ _ => d (by omega), ?_⟩, fun _ _ => .symm ?_, ?_⟩ <;> simp_all [Set.disjoint_left]
  omega

theorem tendstoM_trans (o : ∀ k, 0 ≤ v (a k)) (p : ∀ k, 0 ≤ v (d k)) (h : TendstoM (fun k => (1 - a k) * b k) atTop 0)
    (l : TendstoM (fun k => (1 - b k) * d k) atTop 0) : TendstoM (fun k => (1 - a k) * d k) atTop 0 := fun s =>
  squeeze_zero (by simp) (fun k => by
    grw [sub_zero, sub_zero, ← rks_mul_int_le (p k) s ((1 - a k) * b k), sub_zero, ← rks_int_mul_le (le_v_sub v_one.ge (o k)) s ((1 - b k) * d k), ← rks_add_le]
    exact (congrArg _ (by noncomm_ring)).le) (add_zero (0 : ℝ) ▸ (h s).add (l s))

theorem Converges.apart {e : ℕ → E} (h : Converges e X) (o : 0 ≤ v X) (p : ∀ j, 0 ≤ v (e j)) (d : Pairwise (Disjoint on C))
    (l : ∀ j, Lies (range f ∪ C j) (e j)) (a : f ⫫ z) : img X ⫫ z := by
  classical
  choose T s t l using fun j => (l j).exists_countable
  obtain ⟨⟨Z, w, u, k⟩, A, x, y⟩ := (Frame.apart_iff.1 a).exists_countable, exists_lies X
  obtain ⟨g, F, D⟩ := GaussianFoundations.Site.exists_move_off (countable_range f) ((countable_iUnion t).union x)
    (((countable_iUnion t).union u).mono sdiff_subset) disjoint_sdiff_right
  have D {r} (m : r ∈ (⋃ j, T j) ∪ A) (n : g r ∈ (⋃ j, T j) ∪ Z) : g r ∈ range f := not_not.1 fun q => Set.disjoint_left.1 D ⟨n, q⟩ ⟨r, m, rfl⟩
  have pair (j) : distInMeasureFromZero ((1 - e j) * g • e (j + 1)) = distInMeasureFromZero ((1 - e j) * e (j + 1)) := by
    have K {r} (m : r ∈ T (j + 1)) (n : g r ∈ T j) : g r = r := g.injective (F _ (D (.inl (mem_iUnion.2 ⟨_, m⟩)) (.inl (mem_iUnion.2 ⟨_, n⟩))))
    obtain ⟨q, Q⟩ := GaussianFoundations.Site.exists_extend ((t j).union (t (j + 1))) (f := fun r => if r ∈ T j then r else g r) fun x _ y _ => by
      have := @K x; have := @K y; have := g.injective.eq_iff (a := x) (b := y); grind
    rw [← distInMeasureFromZero_smul (a := _ * e _) q, smul_mul', smul_sub, smul_one, (l j).fixed fun r m => by simp [Q, m], (l (j + 1)).congr (g := q) (h := g)]
    intro r m
    rw [Q r (.inr m), ite_eq_right_iff]
    exact fun n => (F r ((s _ n).elim id fun n => (s _ m).resolve_right (Set.disjoint_left.1 (d (by omega)) n))).symm
  have b := tendstoM_trans p (fun _ => p _) h.1 (h.2.comp (tendsto_add_atTop_nat 1))
  have := tendstoM_trans (a := fun _ => X) (d := fun _ => g • X) (fun _ => o) (fun _ => by simpa) h.2 <|
    tendstoM_trans (b := fun j => g • e (j + 1)) p (fun _ => by simpa) (by simpa [tendstoM_iff_distInMeasureFromZero, pair] using b)
      (by simpa [smul_sub] using (h.1.comp (tendsto_add_atTop_nat 1)).smul g)
  have : X ∣ g • X := ⟨g • X, by simpa [sub_mul, sub_eq_zero] using tendstoM_const.unique this⟩
  rw [img_eq_img.2 ⟨dvd_of_rank this (by simp), this⟩]
  exact img_apart ((y.image g).apart k (Set.disjoint_left.2 (forall_mem_image.2 fun r m n => w n (D (.inr m) (.inr n)))))

end QuaternionForms.Text.Parts
