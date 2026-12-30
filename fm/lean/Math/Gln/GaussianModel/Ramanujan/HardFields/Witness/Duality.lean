import Gln.GaussianModel.Foundations.Cube.Volumes.ConvexDuality
import Gln.GaussianModel.Foundations.Cube.Volumes.Rank

namespace RamanujanBound.HardFields.Witness

open Filter Topology Matrix GaussianFoundations.Cube.CubeVolumes GaussianFoundations.Cost

theorem exists_additive_le {M : Type*} [AddCommMonoid M] (c : M → ℝ) (hadd : ∀ a b, c (a + b) ≤ c a + c b)
    (h0 : ∀ a z, c z ≤ c (a + z)) (m : M) {ε : ℝ} (hε : ∀ n : ℕ, 0 < n → ε * n ≤ c (n • m)) :
    ∃ r : M →+ ℝ, ε ≤ r m ∧ (∀ a, r a ≤ c a) ∧ ∀ a b, (∀ z, c (a + z) ≤ c (b + z)) → r a ≤ r b := by
  have pos a : 0 ≤ c a := by linarith [h0 a a, hadd a a]
  have sub a : Subadditive fun n => c (n • a) := fun i j => by simpa only [add_smul] using hadd _ _
  have ex a : ∃ l, Tendsto (fun n : ℕ => c (n • a) / n) atTop (𝓝 l) :=
    ⟨_, (sub a).tendsto_lim ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (pos _) n.cast_nonneg⟩⟩
  choose q hq using ex
  have rule a b t (h : ∀ z, c (a + z) ≤ c (b + z) + t) : q a ≤ q b + t := by
    have H (n : ℕ) : ∀ z, c (n • a + z) ≤ c (n • b + z) + n * t := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro z
        have h1 := ih (a + z); have h2 := h (n • b + z)
        rw [add_left_comm a, add_left_comm b] at h2
        simp only [succ_nsmul, add_assoc]; push_cast; linarith
    refine le_of_tendsto_of_tendsto (hq a) ((hq b).add_const t) ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have := H n 0
    have hn : (0 : ℝ) < n := mod_cast hn
    simp only [add_zero] at this ⊢; field_simp; exact this
  have qs (n : ℕ) a : q (n • a) = n * q a := by
    refine tendsto_nhds_unique (hq _) ?_
    obtain rfl | hn := n.eq_zero_or_pos
    · simpa using tendsto_const_div_atTop_nhds_zero_nat (c 0)
    refine (((hq a).comp (tendsto_id.atTop_mul_const' hn)).const_mul (n : ℝ)).congr fun k => ?_
    have hn : (0 : ℝ) < n := mod_cast hn
    simp only [Function.comp, id, mul_smul]; push_cast; field_simp
  obtain ⟨r, e, hr⟩ := exists_additive q
    (fun a b => le_of_tendsto_of_tendsto' (hq _) ((hq a).add (hq b)) fun n => by rw [← add_div, smul_add]; gcongr; exact hadd ..)
    qs (fun a z => by simpa using rule z (a + z) 0 fun y => by simpa [add_assoc] using h0 a (z + y)) m
  have R a b t (h : ∀ z, c (a + z) ≤ c (b + z) + t) : r a ≤ r b + t :=
    hr a b t fun z => rule _ _ _ fun y => by simpa only [add_assoc] using h (z + y)
  refine ⟨r, e ▸ ge_of_tendsto (hq m) ((eventually_gt_atTop 0).mono fun n hn => (le_div_iff₀ (mod_cast hn)).2 (hε n hn)),
    fun a => ?_, fun a b h => by simpa using R a b 0 (by simpa)⟩
  simpa using R a 0 (c a) fun z => by rw [zero_add]; linarith [hadd a z]

variable {A : Type} [Ring A]

structure IsMono (c : MatFun A) : Prop where
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (f : Matrix ι' ι A) (m : Matrix ι κ A) : c (f * m) ≤ c m
  right {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ A) (a : Matrix κ κ' A) : c (m * a) ≤ c m
  tri {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ A) (x : Matrix ι κ' A) (b : Matrix ι' κ' A) :
    c (fromBlocks a 0 0 b) ≤ c (fromBlocks a x 0 b)

structure IsRankFun (r : MatFun A) : Prop extends IsMono r where
  add {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ A) (b : Matrix ι' κ' A) :
    r (fromBlocks a 0 0 b) = r a + r b

theorem IsMono.exists_rankFun {c : MatFun A} (h : IsMono c)
    (hadd : ∀ {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ A) (b : Matrix ι' κ' A),
      c (fromBlocks a 0 0 b) ≤ c a + c b)
    {α β : Type} [Fintype α] [Fintype β] (X : Matrix α β A) {ε : ℝ} (hε : ∀ n : ℕ, 0 < n → ε * n ≤ c (blockDiagonal fun _ : Fin n => X)) :
    ∃ r : MatFun A, IsRankFun r ∧ ε ≤ r X ∧ ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ A), r m ≤ c m := by
  classical
  have H : GaussianFoundations.Cube.CubeVolumes.Mono ⊤ ⊤ c := ⟨fun f m _ => h.left f m, fun m a _ => h.right m a⟩
  obtain ⟨r, h1, h2, h3⟩ := exists_additive_le H.lift (fun a b => by induction a; induction b; exact hadd ..)
    (fun a z => by induction a; induction z; exact H.le .inr .inr fun _ _ => rfl) (cls X) (ε := ε) fun n hn => by
      rw [show n • cls X = cls (blockDiagonal fun _ : Fin n => X) by simp [cls_sum]]; exact hε n hn
  refine ⟨fun _ _ _ _ m => r (cls m), ⟨⟨fun f m => h3 _ _ fun z => ?_, fun m a => h3 _ _ fun z => ?_, fun a x b => h3 _ _ fun z => ?_⟩,
    fun a b => by simp only [cls_add, _root_.map_add]⟩, h1, fun m => h2 _⟩ <;> induction z with | h z => ?_
  · simpa [← cls_add, fromBlocks_multiply] using h.left (fromBlocks f 0 0 (1 : Matrix z.ι z.ι A)) (fromBlocks m 0 0 z.m)
  · simpa [← cls_add, fromBlocks_multiply] using h.right (fromBlocks m 0 0 z.m) (fromBlocks a 0 0 (1 : Matrix z.κ z.κ A))
  · have e x : cls (fromBlocks a x 0 b) + cls z.m = cls (fromBlocks a (fromCols x 0) 0 (fromBlocks b 0 0 z.m)) :=
      (cls_add ..).symm.trans (cls_eq (.sumAssoc ..) (.sumAssoc ..) (by simp))
    simpa [e] using h.tri a (fromCols x 0) (fromBlocks b 0 0 z.m)

end RamanujanBound.HardFields.Witness
