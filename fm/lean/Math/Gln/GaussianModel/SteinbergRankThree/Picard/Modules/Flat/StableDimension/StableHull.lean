import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.TupleHulls

namespace SteinbergRankThree.Hodge.Family

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

noncomputable section

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {ι β α : Type} [Finite ι] [Finite β] [Fintype α] {κ : ℕ → ℝ} {Λ : ℝ}
  {N N' A K : ℕ → Ω.Sub ι} {P B : ℕ → Ω.Sub β} {X Y : ℕ → Sys Ω} {R : ℕ → Set Site} {g : Copy V} {f : ℕ → Ω.Map ι β}

variable (𝓕 κ N A Y) in
def termOf (Λ : ℝ) (i : ℕ × Sys Ω × ℝ) : ℝ :=
  rawWith V.const (i.2.2 * 𝓕.unit i.1 ^ 2 * Λ) (N i.1) (A i.1) (i.2.1 * Y i.1) / (i.2.2 * 𝓕.unit i.1 ^ 2 * κ i.1)

variable (𝓕 κ N A) in
abbrev shareOf : ℝ := 𝓕.lim fun n => exc (N n) (A n) / κ n

theorem hullOf_mul (o : g.Off R) (n : ∀ n, On (R n) (N n)) (a : ∀ n, On (R n) (A n)) :
    𝓕.hullOf (κ * g.rank) (fun n => N n ⊓ (g.source n).pow ι) (fun n => A n ⊔ (g.kernel n).pow ι) Y Λ = 𝓕.hullOf κ N A (g.sys * Y) Λ := by
  unfold hullOf; refine congrArg (limUnder 𝓕.late) (funext fun i => ?_)
  have s := (o.disjoint i.1).subset_compl_left
  simp only [Pi.mul_apply]
  rw [mul_left_comm i.2.1, ← rawWith_mul (n _) (a _) (On.mono (g.on_source _) s) (On.mono (g.on_kernel _) s)]; ring

namespace Sized

theorem pi {N A : α → ℕ → Ω.Sub ι} (p : ∀ n, 0 < κ n) (s : ∀ a, 𝓕.Sized κ (N a) (A a)) : 𝓕.Sized κ (fun n => .pi (N · n)) fun n => .pi (A · n) := by
  choose C h using fun a => (s a).size
  exact ⟨p, fun n => Class.pi _ fun a => (s a).source n, fun n => Class.pi _ fun a => (s a).kernel n, ∑ a, C a,
    (eventually_all.2 h).mono fun n h => by rw [excess_pi₂, Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => h a⟩

variable (s : 𝓕.Sized κ N A)
include s

theorem of_le (c : ∀ n, V.const (P n)) (b : ∀ n, V.field (B n)) (l : ∀ n, exc (P n) (B n) ≤ exc (N n) (A n)) : 𝓕.Sized κ P B :=
  ⟨s.pos, c, b, s.size.imp fun _ h => h.mono fun n => (l n).trans⟩

theorem mono (c : ∀ n, V.const (N' n)) (l : N' ≤ N) : 𝓕.Sized κ N' A := s.of_le c s.kernel fun n => by grw [l n]

theorem image (c : ∀ n, V.const (f n).graph) (b : ∀ n, V.field (B n)) (l : ∀ n, (f n).image (N n ⊓ A n) ≤ B n) :
    𝓕.Sized κ (fun n => (f n).image (N n)) B :=
  s.of_le (fun n => Class.HasMap.image (P := V.const.toClass) (c n) (s.source n)) b fun n => by grw [← l n, (f n).excess_image_le₄]; simp

theorem ker (c : ∀ n, V.const (f n).graph) : 𝓕.Sized κ (fun n => N n ⊓ (f n).ker) A :=
  s.mono (fun n => Class.inf _ (s.source n) (Class.HasMap.preimage (P := V.const.toClass) (c n) (Class.bot _))) fun _ => inf_le_left

theorem sup (t : 𝓕.Sized κ N' A) : 𝓕.Sized κ (N ⊔ N') A :=
  let ⟨C, h⟩ := s.size; let ⟨D, k⟩ := t.size; ⟨s.pos, fun n => Class.sup _ (s.source n) (t.source n), s.kernel, C + D, by
    filter_upwards [h, k] with n h k; grw [Pi.sup_apply, excess_sup_le₂, h, k, add_mul]⟩

theorem inf (t : 𝓕.Sized κ N' A) : 𝓕.Sized κ (N ⊓ N') A := s.mono (fun n => Class.inf _ (s.source n) (t.source n)) inf_le_left

theorem prod (t : 𝓕.Sized κ P B) : 𝓕.Sized κ (fun n => (N n).prod (P n)) fun n => (A n).prod (B n) :=
  let ⟨C, h⟩ := s.size; let ⟨D, k⟩ := t.size
  ⟨s.pos, fun n => Class.prod _ (s.source n) (t.source n), fun n => Class.prod _ (s.kernel n) (t.kernel n), C + D, by
    filter_upwards [h, k] with n h k; grw [excess_prod₂, h, k, add_mul]⟩

theorem mul_pow (o : g.Off R) (x : ∀ n, On (R n) (N n)) (a : ∀ n, On (R n) (A n)) :
    𝓕.Sized (κ * g.rank) (fun n => N n ⊓ (g.source n).pow ι) fun n => A n ⊔ (g.kernel n).pow ι :=
  ⟨fun n => mul_pos (s.pos n) (o.pos n), fun n => Class.inf _ (s.source n) (Class.pow _ (g.const n)),
    fun n => Class.sup _ (s.kernel n) (Class.pow _ (g.field n)), s.size.imp fun C h => h.mono fun n h => by
      have l := (o.disjoint n).subset_compl_left; have := o.pos n
      grw [Dims.excess_pow_le_mul (x n) (a n) (On.mono (g.on_source _) l) (On.mono (g.on_kernel _) l), h, mul_assoc]; rfl⟩

theorem tendsto_shareOf : Tendsto (fun n => exc (N n) (A n) / κ n) 𝓕.𝒰 (𝓝 (𝓕.shareOf κ N A)) :=
  let ⟨_, h⟩ := s.size; 𝓕.tendsto_lim (h.mono fun n h => ⟨div_nonneg (exc_nonneg ..) (s.pos n).le, (div_le_iff₀ (s.pos n)).2 h⟩)

theorem shareOf_nonneg : 0 ≤ 𝓕.shareOf κ N A := ge_of_tendsto' s.tendsto_shareOf fun n => div_nonneg (exc_nonneg ..) (s.pos n).le

theorem late (y : 𝓕.Over Y) (l : 0 ≤ Λ) : ∀ᶠ i in 𝓕.late, (i.2.1 * Y i.1).Over V.const V.field ∧ 0 ≤ i.2.2 * 𝓕.unit i.1 ^ 2 * Λ ∧
    0 ≤ i.2.2 * 𝓕.unit i.1 ^ 2 * κ i.1 := by
  filter_upwards [𝓕.eventually_over_and_pos, 𝓕.tendsto_fst_ultrafilter.eventually y] with i ⟨o, _⟩ y
  have := s.pos i.1
  exact ⟨o.mul y, by positivity, by positivity⟩

variable [Complete Ω]

theorem exists_packed : ∃ X : ℕ → Sys Ω, ∀ n, Packed V.const V.field (N n) (A n) (X n) := by
  choose X _ h _ using fun n => Hodge.exists_packed V.polarised_const_rich V.le (s.source n) (s.source n) (s.kernel n) le_rfl
  exact ⟨X, h⟩

variable (y : 𝓕.Over Y) (l : 0 ≤ Λ)
include y l

theorem tendsto_packed (x : ∀ n, Packed V.const V.field (N n) (A n) (X n)) :
    Tendsto (𝓕.termOf κ N A Y Λ) 𝓕.late (𝓝 (𝓕.shareOf κ N A * 𝓕.hull (X * Y) Λ)) :=
  ((s.tendsto_shareOf.comp 𝓕.tendsto_fst_ultrafilter).mul (tendsto_term (.mul (.of_forall fun n => (x n).source) y.sourced) l)).congr' <|
    (s.late y l).mono fun i h => by
      rw [termOf, (x _).hull h.1.top h.2.1, term, Pi.mul_apply, mul_left_comm i.2.1, Function.comp_apply]; ring

theorem hullOf_packed (x : ∀ n, Packed V.const V.field (N n) (A n) (X n)) : 𝓕.hullOf κ N A Y Λ = 𝓕.shareOf κ N A * 𝓕.hull (X * Y) Λ :=
  (s.tendsto_packed y l x).limUnder_eq

theorem tendsto_termOf : Tendsto (𝓕.termOf κ N A Y Λ) 𝓕.late (𝓝 (𝓕.hullOf κ N A Y Λ)) :=
  let ⟨_, x⟩ := s.exists_packed; tendsto_nhds_limUnder ⟨_, s.tendsto_packed y l x⟩

theorem hullOf_nonneg : 0 ≤ 𝓕.hullOf κ N A Y Λ := ge_of_tendsto (s.tendsto_termOf y l) <|
  (s.late y l).mono fun _ h => div_nonneg (div_nonneg (unnormalisedHull_nonneg h.2.1) h.1.pos.le) h.2.2

theorem hullOf_mono (c : ∀ n, V.const (N' n)) (le : N' ≤ N) : 𝓕.hullOf κ N' A Y Λ ≤ 𝓕.hullOf κ N A Y Λ :=
  le_of_tendsto_of_tendsto ((s.mono c le).tendsto_termOf y l) (s.tendsto_termOf y l) <|
    (s.late y l).mono fun _ h => div_le_div_of_nonneg_right (rawWith_mono h.2.1 (le _)) h.2.2

theorem hullOf_submodular (t : 𝓕.Sized κ N' A) :
    𝓕.hullOf κ (N ⊔ N') A Y Λ + 𝓕.hullOf κ (N ⊓ N') A Y Λ ≤ 𝓕.hullOf κ N A Y Λ + 𝓕.hullOf κ N' A Y Λ :=
  le_of_tendsto_of_tendsto (((s.sup t).tendsto_termOf y l).add ((s.inf t).tendsto_termOf y l)) ((s.tendsto_termOf y l).add (t.tendsto_termOf y l)) <|
    (s.late y l).mono fun _ h => by simp only [termOf, ← add_div]; exact div_le_div_of_nonneg_right (rawWith_submodular h.2.1) h.2.2

theorem hullOf_chain (c : ∀ n, V.const (f n).graph) (b : ∀ n, V.field (B n)) (le : ∀ n, (f n).image (N n ⊓ A n) ≤ B n) :
    𝓕.hullOf κ (fun n => N n ⊓ (f n).ker) A Y Λ + 𝓕.hullOf κ (fun n => (f n).image (N n)) B Y Λ ≤ 𝓕.hullOf κ N A Y Λ :=
  le_of_tendsto_of_tendsto (((s.ker c).tendsto_termOf y l).add ((s.image c b le).tendsto_termOf y l)) (s.tendsto_termOf y l) <|
    (s.late y l).mono fun _ h => by
      simp only [termOf, ← add_div]; exact div_le_div_of_nonneg_right (rawWith_chain' (c _) h.2.1 (s.source _) h.1.source (le _)) h.2.2

theorem hullOf_prod (t : 𝓕.Sized κ P B) :
    𝓕.hullOf κ (fun n => (N n).prod (P n)) (fun n => (A n).prod (B n)) Y Λ = 𝓕.hullOf κ N A Y Λ + 𝓕.hullOf κ P B Y Λ :=
  tendsto_nhds_unique_of_eventuallyEq ((s.prod t).tendsto_termOf y l) ((s.tendsto_termOf y l).add (t.tendsto_termOf y l)) <|
    (s.late y l).mono fun _ h => by simp only [termOf, ← add_div, rawWith_prod h.2.1 (s.source _) (t.source _) h.1.source]

omit s in
theorem hullOf_pi {N A : α → ℕ → Ω.Sub ι} (p : ∀ n, 0 < κ n) (s : ∀ a, 𝓕.Sized κ (N a) (A a)) :
    𝓕.hullOf κ (fun n => .pi (N · n)) (fun n => .pi (A · n)) Y Λ = ∑ a, 𝓕.hullOf κ (N a) (A a) Y Λ :=
  tendsto_nhds_unique_of_eventuallyEq ((pi p s).tendsto_termOf y l) (tendsto_finsetSum _ fun a _ => (s a).tendsto_termOf y l) <|
    ((pi p s).late y l).mono fun i h => by simp only [termOf, ← Finset.sum_div, rawWith_pi h.2.1 (fun a => (s a).source i.1) h.1.source]

end Sized

end

end SteinbergRankThree.Hodge.Family
