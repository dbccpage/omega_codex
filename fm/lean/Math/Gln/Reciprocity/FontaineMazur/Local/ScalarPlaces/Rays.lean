import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Basic

noncomputable section

open MetricLattice Topology
open Filter hiding map_sup map_inf map_top map_bot

namespace FontaineMazurTheory.Local.NewPlaces

open IndexRelabelling Move

variable {Λ : DepthSpace} {G : Ground Λ} {I : Ideals G} {a b : I.Lat} {S : G.Sub}

def OnNoFactor (a : I.Lat) : Prop := ∀ f, I.rename f a = a

namespace OnNoFactor

theorem both_eq (f g : ℕ ↪ ℕ) (n : ℕ) : both f g n = if n % 2 = 0 then 2 * f (n / 2) else 2 * g (n / 2) + 1 := rfl

theorem of_both (h : ∀ f g, I.rename (both f g) a = a) : OnNoFactor a := by
  have key (f : ℕ ↪ ℕ) : I.rename (f.trans even) a = a := by
    let H := join ((even.trans f).trans even) (both (odd.trans f) (.refl ℕ)) fun m n => by
      simp only [both_eq, Function.Embedding.trans_apply, even_apply, odd_apply]
      split_ifs
      · simp; omega
      · omega
    have e₁ : (both (.refl ℕ) even).trans H = f.trans even := natEmbedding_ext_even_odd (by ext; simp [H, both]) (by ext; simp [H, both])
    have e₂ : (both (.refl ℕ) odd).trans H = both (even.trans f) (.refl ℕ) := natEmbedding_ext_even_odd (by ext; simp [H, both]) (by ext; simp [H, both])
    have := h (even.trans f) (.refl ℕ)
    rw [← e₂, ← I.rename_rename, h] at this
    rw [← e₁, ← I.rename_rename, h, this]
  exact fun f => (I.isometry_rename even).injective (by rw [I.rename_rename, key]; exact (key (.refl ℕ)).symm)

theorem mul (ha : OnNoFactor a) (hb : OnNoFactor b) : OnNoFactor (I.mul a b) := of_both fun f g => by rw [I.mul_natural, ha, hb]

theorem loss_eq (ha : OnNoFactor a) (h : S.FinDeg) : I.loss a S = -(val S * val a) := by
  have := I.loss_mul_left h ⊤ a
  rw [I.top_mul, ha, I.top_loss h, G.left_eq] at this
  rw [← I.loss_rename h even, ha, this]; ring

variable (I) in
@[ext] structure Bundled where
  ideal : I.Lat
  fixed : OnNoFactor ideal

instance : CommMonoid (Bundled I) where
  mul a b := ⟨_, a.2.mul b.2⟩
  one := ⟨⊤, I.rename_top⟩
  mul_one a := Bundled.ext ((I.mul_top _).trans (a.2 _))
  one_mul a := Bundled.ext ((I.top_mul _).trans (a.2 _))
  mul_comm a b := Bundled.ext ((a.2.mul b.2 _).symm.trans (I.mul_comm ..))
  mul_assoc a b c := by
    let H := join (both (.refl ℕ) even) (odd.trans odd) fun m n => by
      simp only [both_eq, Function.Embedding.trans_apply, even_apply, odd_apply]
      split_ifs <;> omega
    exact Bundled.ext (((a.2.mul b.2).mul c.2 H).symm.trans
      (I.mul_assoc (by ext; simp [H, both]) (by ext; simp [H, both]) (by ext; simp [H, both]) ..))

theorem Bundled.ideal_mul (a b : Bundled I) : (a * b).ideal = I.mul a.ideal b.ideal := rfl

theorem Bundled.mul_le (a b : Bundled I) : (a * b).ideal ≤ a.ideal :=
  (I.mul_mono le_rfl le_top).trans_eq ((I.mul_top _).trans (a.2 _))

end OnNoFactor

open OnNoFactor in
theorem Ideals.IsClosed.exists_ray_le (h : I.IsClosed) {ι : Type} [Countable ι] [Nonempty ι] (a : ι → I.Ray) :
    ∃ b : I.Ray, ∀ i, ∀ t ≥ 0, ∃ s ≥ 0, b s ≤ a i t := by
  have := h.complete
  obtain ⟨e, onto⟩ := exists_surjective_nat ι
  let c (t : ℝ) (k : ℕ) : Bundled I := ⟨a (e k) (|t| / 2 ^ (k + 1)), (a _).rename_eq (by positivity)⟩
  let p (t : ℝ) (n : ℕ) : I.Lat := (∏ k ∈ .range n, c t k).ideal
  have anti t : Antitone (p t) := antitone_nat_of_succ_le fun n => by
    simp only [p, Finset.prod_range_succ]; exact Bundled.mul_le ..
  have size t n : val (p t n) = |t| / 2 ^ n - |t| := by
    induction n with
    | zero => exact I.val_top.trans (by simp)
    | succ n ih =>
      simp only [p, Finset.prod_range_succ, Bundled.ideal_mul, I.val_mul] at ih ⊢
      rw [ih, (a _).val_eq (by positivity)]; ring
  choose b lim using fun t => exists_tendsto_of_antitone (C := -|t|) (anti t) fun n => by
    rw [size]; linarith [show 0 ≤ |t| / 2 ^ n by positivity]
  refine ⟨⟨b, fun {t} ht => ?_, fun {t} _ f => ?_, fun {s t} hs ht => ?_⟩, fun i t ht => ?_⟩
  · refine tendsto_nhds_unique ((continuous_val.tendsto _).comp (lim t)) ?_
    simpa [Function.comp_def, size, abs_of_nonneg ht] using
      ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop t).sub_const t
  · exact tendsto_nhds_unique (((I.isometry_rename f).continuous.tendsto _).comp (lim t))
      ((lim t).congr fun n => (Bundled.fixed _ f).symm)
  · have cont := (uniformContinuous_uncurry_of_dist_le (I.dist_mul_le)).continuous
    refine tendsto_nhds_unique ((cont.tendsto (b s, b t)).comp ((lim s).prodMk_nhds (lim t))) ((lim _).congr fun n => ?_)
    have each k : c (s + t) k = c s k * c t k := Bundled.ext <| by
      rw [Bundled.ideal_mul, (a _).mul_eq (by positivity) (by positivity)]
      simp only [c, abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (add_nonneg hs ht), add_div]
    simp only [p, each, Finset.prod_mul_distrib]; rfl
  · obtain ⟨k, rfl⟩ := onto i
    refine ⟨t * 2 ^ (k + 1), by positivity, ((anti _).le_of_tendsto (lim _) (k + 1)).trans ?_⟩
    simp only [p, Finset.prod_range_succ_comm]
    exact (Bundled.mul_le ..).trans (by simp [c, abs_of_nonneg ht])

end FontaineMazurTheory.Local.NewPlaces
