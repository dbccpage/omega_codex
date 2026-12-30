import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.StableHull
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.FillingLemma

namespace SteinbergRankThree.Hodge.Family

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {ι β α : Type} [Finite ι] [Finite β] [Fintype α] {κ : ℕ → ℝ} {Λ : ℝ}
  {N N' A K : ℕ → Ω.Sub ι} {P B : ℕ → Ω.Sub β} {X Y Y' L : ℕ → Sys Ω} {R : ℕ → Set Site} {g : Copy V} {f : ℕ → Ω.Map ι β}

omit [Complete Ω] in
theorem dimOf_mul (o : g.Off R) (n : ∀ n, On (R n) (N n)) (a : ∀ n, On (R n) (A n)) :
    𝓕.dimOf (κ * g.rank) (fun n => N n ⊓ (g.source n).pow ι) (fun n => A n ⊔ (g.kernel n).pow ι) Y = 𝓕.dimOf κ N A (g.sys * Y) :=
  iSup_congr fun _ => hullOf_mul o n a

theorem Sized.dimOf_packed (s : 𝓕.Sized κ N A) (y : 𝓕.Over Y) (x : ∀ n, Packed V.const V.field (N n) (A n) (X n)) :
    𝓕.dimOf κ N A Y = 𝓕.shareOf κ N A * 𝓕.dim (X * Y) := by
  simp only [dimOf, dim, s.hullOf_packed y (Nat.cast_nonneg _) x, Real.mul_iSup_of_nonneg s.shareOf_nonneg]

theorem Sized.dimOf_eq {N A : ℕ → Ω.Sub Unit} (s : 𝓕.Sized κ N A) (y : 𝓕.Over Y) :
    𝓕.dimOf κ N A Y = 𝓕.lim (fun n => exc (N n) (A n) / κ n) * 𝓕.dim ((fun n => sys (N n) (A n)) * Y) :=
  s.dimOf_packed y fun n => packed_sys (s.source n) (s.kernel n)

theorem Sized.tempered {N A : ℕ → Ω.Sub Unit} (s : 𝓕.Sized κ N A)
    (m : 0 < 𝓕.lim (fun n => exc (N n) (A n) / κ n) → 𝓕.Modest fun n => sys (N n) (A n)) : 𝓕.Tempered κ N A := by
  have e {Y Λ} (y : 𝓕.Over Y) (l : 0 ≤ Λ) := s.hullOf_packed y l fun n => packed_sys (s.source n) (s.kernel n)
  obtain z | z := s.shareOf_nonneg.eq_or_lt
  · exact ⟨s, 0, fun Y w y Λ l => by simp [e (.of_width y) l, ← z]⟩
  obtain ⟨c, h⟩ := (m z).le
  exact ⟨s, 𝓕.shareOf κ N A * c, fun Y w y Λ l => by grw [e (.of_width y) l, h Y w y Λ l, mul_assoc]⟩

theorem Sized.dimOf_nonneg (s : 𝓕.Sized κ N A) (y : 𝓕.Over Y) : 0 ≤ 𝓕.dimOf κ N A Y := Real.iSup_nonneg fun Λ => s.hullOf_nonneg y Λ.cast_nonneg

theorem Sized.hullOf_null (s : 𝓕.Sized κ K A) (z : 𝓕.Little κ fun n => exc (K n) (A n)) (y : 𝓕.Over Y) (l : 0 ≤ Λ) : 𝓕.hullOf κ K A Y Λ = 0 := by
  rw [s.hullOf_packed y l s.exists_packed.choose_spec, ← s.shareOf_nonneg.antisymm (le_of_forall_gt_imp_ge_of_dense fun ε e =>
    le_of_tendsto s.tendsto_shareOf ((z ε e).mono fun n => (div_le_iff₀ (s.pos n)).2)), zero_mul]

namespace Tempered

theorem pi {N A : α → ℕ → Ω.Sub ι} (p : ∀ n, 0 < κ n) (t : ∀ a, 𝓕.Tempered κ (N a) (A a)) :
    𝓕.Tempered κ (fun n => .pi (N · n)) fun n => .pi (A · n) := by
  choose c h using fun a => (t a).le
  refine ⟨.pi p (t · |>.toSized), ∑ a, c a, fun Y w y Λ l => ?_⟩
  rw [Sized.hullOf_pi (.of_width y) l p (t · |>.toSized), Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => h a Y w y Λ l

variable (t : 𝓕.Tempered κ N A)
include t

theorem modest_packed (x : ∀ n, Packed V.const V.field (N n) (A n) (X n)) (p : 0 < 𝓕.shareOf κ N A) : 𝓕.Modest X := by
  obtain ⟨c, h⟩ := t.le
  refine ⟨(t.tendsto_shareOf.eventually_const_lt p).mono fun n h => ⟨(x n).source, (x n).kernel, ?_⟩, c / 𝓕.shareOf κ N A, fun Y w y Λ l => ?_⟩
  · exact (X n).rank_nonneg.lt_of_ne' fun z => by simp [(x n).rank, z] at h
  · rw [div_mul_eq_mul_div, le_div_iff₀' p, ← t.hullOf_packed (.of_width y) l x]; exact h Y w y Λ l

omit t in
theorem modest {N A : ℕ → Ω.Sub Unit} (t : 𝓕.Tempered κ N A) (p : 0 < 𝓕.lim fun n => exc (N n) (A n) / κ n) : 𝓕.Modest fun n => sys (N n) (A n) :=
  t.modest_packed (fun n => packed_sys (t.source n) (t.kernel n)) p

theorem mono (c : ∀ n, V.const (N' n)) (le : N' ≤ N) : 𝓕.Tempered κ N' A :=
  ⟨t.toSized.mono c le, t.le.imp fun _ h Y w y Λ l => (t.hullOf_mono (.of_width y) l c le).trans (h Y w y Λ l)⟩

theorem image (c : ∀ n, V.const (f n).graph) (b : ∀ n, V.field (B n)) (le : ∀ n, (f n).image (N n ⊓ A n) ≤ B n) :
    𝓕.Tempered κ (fun n => (f n).image (N n)) B := ⟨t.toSized.image c b le, t.le.imp fun _ h Y w y Λ l => by
  linarith [h Y w y Λ l, t.hullOf_chain (.of_width y) l c b le, (t.ker c).hullOf_nonneg (.of_width y) l]⟩

theorem sup (t' : 𝓕.Tempered κ N' A) : 𝓕.Tempered κ (N ⊔ N') A :=
  let ⟨c, h⟩ := t.le; let ⟨d, k⟩ := t'.le; ⟨t.toSized.sup t'.toSized, c + d, fun Y w y Λ l => by
    linarith [h Y w y Λ l, k Y w y Λ l, t.hullOf_submodular (.of_width y) l t'.toSized, (t.inf t'.toSized).hullOf_nonneg (.of_width y) l]⟩

theorem null (c : ∀ n, V.const (K n)) (z : 𝓕.Little κ fun n => exc (K n) (A n)) : 𝓕.Tempered κ K A :=
  have s : 𝓕.Sized κ K A := ⟨t.pos, c, t.kernel, 1, z 1 one_pos⟩
  ⟨s, 0, fun Y w y Λ l => by simp [s.hullOf_null z (.of_width y) l]⟩

theorem prod (t' : 𝓕.Tempered κ P B) : 𝓕.Tempered κ (fun n => (N n).prod (P n)) fun n => (A n).prod (B n) :=
  let ⟨c, h⟩ := t.le; let ⟨d, k⟩ := t'.le; ⟨t.toSized.prod t'.toSized, c + d, fun Y w y Λ l => by
    linarith [h Y w y Λ l, k Y w y Λ l, t.hullOf_prod (.of_width y) l t'.toSized]⟩

theorem mul_pow (o : g.Off R) (n : ∀ n, On (R n) (N n)) (a : ∀ n, On (R n) (A n)) (m : 𝓕.Mild g.sys) :
    𝓕.Tempered (κ * g.rank) (fun n => N n ⊓ (g.source n).pow ι) fun n => A n ⊔ (g.kernel n).pow ι := by
  obtain ⟨X, x⟩ := t.exists_packed
  use t.toSized.mul_pow o n a
  simp only [hullOf_mul o n a]
  obtain z | z := t.shareOf_nonneg.eq_or_lt
  · exact ⟨0, fun Y w y Λ l => by simp [t.hullOf_packed (m.over.mul (.of_width y)) l x, ← z]⟩
  obtain ⟨c, h⟩ := (m.out (t.modest_packed x z)).le
  exact ⟨𝓕.shareOf κ N A * c, fun Y w y Λ l => by grw [t.hullOf_packed (m.over.mul (.of_width y)) l x, ← mul_assoc X, h Y w y Λ l, mul_assoc]⟩

theorem dimOf_congr (e : 𝓕.Equivalent Y Y') : 𝓕.dimOf κ N A Y = 𝓕.dimOf κ N A Y' := by
  obtain ⟨X, x⟩ := t.exists_packed
  rw [t.dimOf_packed e.left x, t.dimOf_packed e.right x]
  obtain z | z := t.shareOf_nonneg.eq_or_lt
  exacts [by simp [← z], congrArg _ (iSup_congr fun Λ => e.hull_eq (t.modest_packed x z) Λ.cast_nonneg)]

variable (y : 𝓕.Mild Y)
include y

theorem tendsto_hullOf : Tendsto (fun Λ : ℕ => 𝓕.hullOf κ N A Y Λ) atTop (𝓝 (𝓕.dimOf κ N A Y)) := by
  obtain ⟨X, x⟩ := t.exists_packed
  simp only [t.dimOf_packed y.over x, t.hullOf_packed y.over (Nat.cast_nonneg _) x]
  obtain z | z := t.shareOf_nonneg.eq_or_lt
  · simp [← z]
  have m := y.out (t.modest_packed x z)
  exact ((m.finiteDim.tendsto m.over.sourced).comp tendsto_natCast_atTop_atTop).const_mul _

theorem dimOf_mono (c : ∀ n, V.const (N' n)) (l : N' ≤ N) : 𝓕.dimOf κ N' A Y ≤ 𝓕.dimOf κ N A Y :=
  le_of_tendsto_of_tendsto' ((t.mono c l).tendsto_hullOf y) (t.tendsto_hullOf y) fun Λ => t.hullOf_mono y.over Λ.cast_nonneg c l

theorem dimOf_le_mul (l : 𝓕.Mild L) : 𝓕.dimOf κ N A Y ≤ 𝓕.dimOf κ N A (Y * L) := by
  obtain ⟨X, x⟩ := t.exists_packed
  rw [t.dimOf_packed y.over x, t.dimOf_packed (y.mul l).over x, ← mul_assoc X]
  obtain z | z := t.shareOf_nonneg.eq_or_lt
  · simp [← z]
  have m := y.out (t.modest_packed x z)
  grw [(covers_mul m.over l.over).dim_le (l.out m).over m.over (l.out m).finiteDim]

theorem dimOf_submodular (t' : 𝓕.Tempered κ N' A) : 𝓕.dimOf κ (N ⊔ N') A Y + 𝓕.dimOf κ (N ⊓ N') A Y ≤ 𝓕.dimOf κ N A Y + 𝓕.dimOf κ N' A Y :=
  le_of_tendsto_of_tendsto' (((t.sup t').tendsto_hullOf y).add ((t.mono (t.inf t'.toSized).source inf_le_left).tendsto_hullOf y))
    ((t.tendsto_hullOf y).add (t'.tendsto_hullOf y)) fun Λ => t.hullOf_submodular y.over Λ.cast_nonneg t'.toSized

theorem dimOf_sup_null (c : ∀ n, V.const (K n)) (z : 𝓕.Little κ fun n => exc (K n) (A n)) : 𝓕.dimOf κ (N ⊔ K) A Y = 𝓕.dimOf κ N A Y := by
  have k := t.null c z
  have : 𝓕.dimOf κ K A Y = 0 := by simp [dimOf, k.hullOf_null z y.over]
  linarith [t.dimOf_submodular y k, (t.inf k.toSized).dimOf_nonneg y.over, (t.sup k).dimOf_mono y t.source le_sup_left]

theorem dimOf_chain (c : ∀ n, V.const (f n).graph) (b : ∀ n, V.field (B n)) (l : ∀ n, (f n).image (N n ⊓ A n) ≤ B n) :
    𝓕.dimOf κ (fun n => N n ⊓ (f n).ker) A Y + 𝓕.dimOf κ (fun n => (f n).image (N n)) B Y ≤ 𝓕.dimOf κ N A Y :=
  le_of_tendsto_of_tendsto' (((t.mono (t.ker c).source fun _ => inf_le_left).tendsto_hullOf y).add ((t.image c b l).tendsto_hullOf y))
    (t.tendsto_hullOf y) fun Λ => t.hullOf_chain y.over Λ.cast_nonneg c b l

theorem dimOf_image_le (c : ∀ n, V.const (f n).graph) (b : ∀ n, V.field (B n)) (l : ∀ n, (f n).image (N n ⊓ A n) ≤ B n) :
    𝓕.dimOf κ (fun n => (f n).image (N n)) B Y ≤ 𝓕.dimOf κ N A Y := by
  linarith [t.dimOf_chain y c b l, (t.ker c).dimOf_nonneg y.over]

theorem dimOf_prod (t' : 𝓕.Tempered κ P B) :
    𝓕.dimOf κ (fun n => (N n).prod (P n)) (fun n => (A n).prod (B n)) Y = 𝓕.dimOf κ N A Y + 𝓕.dimOf κ P B Y :=
  tendsto_nhds_unique (((t.prod t').tendsto_hullOf y).congr fun Λ => t.hullOf_prod y.over Λ.cast_nonneg t'.toSized)
    ((t.tendsto_hullOf y).add (t'.tendsto_hullOf y))

theorem dimOf_image_sup (t' : 𝓕.Tempered κ P B) (c : ∀ n, V.const (f n).graph) (l : ∀ n, (f n).image (N n ⊓ A n) ≤ B n) (k : ∀ n, V.const (N' n))
    (le : N' ≤ N) (m : ∀ n, (f n).image (N' n) ≤ P n) :
    𝓕.dimOf κ (fun n => (f n).image (N n) ⊔ P n) B Y + 𝓕.dimOf κ N' A Y ≤ 𝓕.dimOf κ N A Y + 𝓕.dimOf κ P B Y := by
  let d (n) : Ω.Map (ι ⊕ β) β := (f n).comp (.ofMat .fst) + .ofMat .snd
  have cd (n) : V.const (d n).graph := Class.HasMap.add (P := V.const.toClass) (.comp (c n) (.ofMat _)) (.ofMat _)
  have ld (n) : (d n).image ((N n).prod (P n) ⊓ (A n).prod (B n)) ≤ B n := Lin.Map.image_le_iff.2 fun x h => by
    simp only [mem_inf, Lin.Sub.mem_prod] at h
    simpa [d] using add_mem (l n (Lin.Map.mem_image.2 ⟨_, ⟨h.1.1, h.2.1⟩, rfl⟩)) h.2.2
  have p := t.prod t'; have q := p.mono (p.ker cd).source fun _ => inf_le_left
  have cf (_ : ℕ) : V.const (Lin.Map.ofMat (L := Ω) (.fst : Mat (ι ⊕ β) ι)).graph := Class.HasMap.ofMat (P := V.const.toClass) _
  have lf (n) : (Lin.Map.ofMat .fst).image ((N n).prod (P n) ⊓ (d n).ker ⊓ (A n).prod (B n)) ≤ A n := by grw [inf_le_right]; simp
  grw [← t.dimOf_prod y t', ← p.dimOf_chain y cd t'.kernel ld, add_comm, ← q.dimOf_image_le y cf t.kernel lf]
  refine add_le_add ((q.image cf t.kernel lf).dimOf_mono y k fun n x h => ?_)
    ((p.image cd t'.kernel ld).dimOf_mono y ((t.image c t'.kernel l).sup t').source fun n x h => ?_)
  · exact Lin.Map.mem_image.2 ⟨Sum.elim x (-f n x), by simpa [d] using ⟨⟨le n h, m n (Lin.Map.mem_image.2 ⟨_, h, rfl⟩)⟩, add_neg_cancel (f n x)⟩, by simp⟩
  · obtain ⟨_, a, z, b, rfl⟩ := Lin.Sub.mem_sup.1 h
    obtain ⟨x, i, rfl⟩ := Lin.Map.mem_image.1 a
    exact Lin.Map.mem_image.2 ⟨Sum.elim x z, by simp [i, b], by simp [d]⟩

theorem fill (c : ∀ n, V.const (N' n)) (l : N' ≤ N) (h : ∀ η > 0, ∃ q, 𝓕.IsProductOfWidth η q ∧ 𝓕.dimOf κ N A (Y * q) ≤ 𝓕.dimOf κ N' A (Y * q)) (m : 𝓕.Mild L) :
    𝓕.dimOf κ N A (Y * L) ≤ 𝓕.dimOf κ N' A (Y * L) := by
  choose X' X x' x s using fun n => exists_packed V.polarised_const_rich V.le (c n) (t.source n) (t.kernel n) (l n)
  have t' := t.mono c l; have o := (y.mul m).over
  obtain z | z := t.shareOf_nonneg.eq_or_lt
  · simpa [t.dimOf_packed o x, ← z] using t'.dimOf_nonneg o
  obtain ⟨σ, s⟩ := exists_hasShare (𝓕 := 𝓕) (.of_forall s)
  have d := t.modest_packed x z
  have e : 𝓕.shareOf κ N' A = 𝓕.shareOf κ N A * σ := tendsto_nhds_unique_of_eventuallyEq t'.tendsto_shareOf (t.tendsto_shareOf.mul s.share) <|
    d.over.mono fun n o => by have := o.pos; simp only [(x n).rank, (x' n).rank]; field_simp
  refine le_of_tendsto_of_tendsto' (t.tendsto_hullOf (y.mul m)) (t'.tendsto_hullOf (y.mul m)) fun Λ => ?_
  rw [t.hullOf_packed o Λ.cast_nonneg x, t'.hullOf_packed o Λ.cast_nonneg x', e, mul_assoc, mul_le_mul_iff_right₀ z, ← mul_assoc X, ← mul_assoc X']
  refine (s.mul_right y.over).fill (y.out d) (fun η p => (h η p).imp fun q ⟨w, h⟩ => ⟨w, ?_⟩) (m.modest_of d) Λ.cast_nonneg
  have o := y.over.mul (.of_width w.width)
  rwa [t.dimOf_packed o x, t'.dimOf_packed o x', e, mul_assoc, mul_le_mul_iff_right₀ z, ← mul_assoc X, ← mul_assoc X'] at h

omit t y in
theorem mul {f : Copy V} (t : 𝓕.Tempered κ f.source f.kernel) (o : g.Off f.sites) (m : 𝓕.Mild g.sys) :
    𝓕.Tempered (κ * g.rank) (f.mul g).source (f.mul g).kernel := by
  simpa only [pow_unit, Copy.mul] using t.mul_pow o f.on_source f.on_kernel m

end Tempered

theorem dimOf_pi {N A : α → ℕ → Ω.Sub ι} (p : ∀ n, 0 < κ n) (t : ∀ a, 𝓕.Tempered κ (N a) (A a)) (y : 𝓕.Mild Y) :
    𝓕.dimOf κ (fun n => .pi (N · n)) (fun n => .pi (A · n)) Y = ∑ a, 𝓕.dimOf κ (N a) (A a) Y :=
  tendsto_nhds_unique (((Tempered.pi p t).tendsto_hullOf y).congr fun Λ => Sized.hullOf_pi y.over Λ.cast_nonneg p (t · |>.toSized))
    (tendsto_finsetSum _ fun a _ => (t a).tendsto_hullOf y)

end SteinbergRankThree.Hodge.Family
