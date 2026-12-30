import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Points
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace SteinbergForms.Filling
open Filter Topology RankTwoForms Matrix
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots Shtuka)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {G I : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {𝔸 : I → Set (Roots ℂ_[ℓ])} {t : ℝ}
  {x : I → G × Shtuka Cl n} {l l' l'' : Wall n} {z : Shtuka Cl n} {W : Set (Wall n)}

theorem Limit.one_lt : (1 : ℝ) < ℓ := mod_cast (Fact.out : Nat.Prime ℓ).one_lt
theorem Limit.pos : (0 : ℝ) < ℓ := one_pos.trans one_lt

def sideSize (t : ℝ) (k : Fin 2) : ℝ := if k = 0 then 1 else t

def shift (g : G × SL(n, ℚ_[ℓ])) (x : G × Shtuka Cl n) : G × Shtuka Cl n := (x.1 * g.1, x.2.translate g.2.1)

@[simp] theorem shift_one : shift (1 : G × SL(n, ℚ_[ℓ])) = id := by ext1; simp [shift]
theorem shift_mul (g h : G × SL(n, ℚ_[ℓ])) (x) : shift (g * h) x = shift h (shift g x) := by simp [shift, mul_assoc, Shtuka.translate_mul]

namespace Wall

theorem abs_add_le (a : l'.side = l.side) (b : l''.side = l.side) (e : l''.form = l.form + l'.form) (z) : l''.abs z ≤ max (l.abs z) (l'.abs z) := by
  simp only [abs, a, b, e]; split; exacts [z.first_add_le .., Shtuka.second_add_le ..]

variable (o : Roots.log z.base ≠ 0)
include o

theorem abs_le (l : Wall n) : (l.abs z : ℝ) ≤ ‖l.form‖ ^ sideSize z.base.size l.side := by
  unfold abs sideSize; split
  exacts [by rw [Real.rpow_one]; exact z.first_le _, Shtuka.second_le o _]

theorem abs_smul {c : ℚ_[ℓ]} (a : l'.side = l.side) (e : l'.form = c • l.form) : (l'.abs z : ℝ) = ‖c‖ ^ sideSize z.base.size l.side * l.abs z := by
  simp only [abs, sideSize, a, e]; split <;> simp [Shtuka.first_const_smul, Shtuka.second_const_smul o]

theorem abs_sl_smul (γ : SL(n, ℚ_[ℓ])) (l : Wall n) : l.abs (γ • z) = l.abs z := by
  rw [abs, Shtuka.second_sl_smul o, Shtuka.first, Shtuka.sl_smul, z.period_smul (by simp)]; rfl

theorem isGreatest_abs (k) : IsGreatest (Set.range fun j => (coord k j).abs z) 1 := by
  refine ⟨?_, Set.forall_mem_range.2 fun j => by simpa [coord, Pi.norm_single] using abs_le o (coord k j)⟩
  by_cases h : k = 0
  · exact z.period_spec.2.1.imp fun j e => by simp [abs, coord, h, Shtuka.first, Pi.single_apply, e]
  · obtain ⟨j, -, e⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty fun j => z.second (Pi.single j 1)
    exact ⟨j, by simp [abs, coord, h, ← e, Shtuka.sup_second o]⟩

theorem abs_translate (b : SL(n, ℚ_[ℓ])) (k) : ∃ c > 0, ∀ l : Wall n, l.side = k → l.abs (z.translate b.1) = c * (b • l).abs z := by
  by_cases h : k = 0
  · obtain ⟨C, l⟩ := Shtuka.norm_log_base_le Cl n (r := ‖z.entry‖) (by simp [pi_norm_lt_iff, Roots.norm_lt_one])
    obtain ⟨c, p, e⟩ := Shtuka.first_translate (z := z) (b := b.1) (fun e => o (by simpa [e] using l z le_rfl)) (by simp)
    exact ⟨c, p, fun l s => by simp [abs, s, h, e, form_smul, mat]⟩
  · obtain ⟨c, p, e⟩ := Shtuka.second_translate (b := b.1) o (by simp)
    exact ⟨c, p, fun l s => by simpa [abs, s, h, form_smul, mat, mulVec_transpose, adjugate_mul] using e (l.form ᵥ* (b⁻¹).1)⟩

end Wall

variable (𝒰 𝔸 t) in
structure Based : Prop where
  pos : 0 < t
  log_ne : ∀ᶠ i in 𝒰, ∀ y ∈ 𝔸 i, Roots.log y ≠ 0
  size {y : I → Roots ℂ_[ℓ]} : (∀ᶠ i in 𝒰, y i ∈ 𝔸 i) → Tendsto (fun i => (y i).size) 𝒰 (𝓝 t)

variable (𝒰) in
open Classical in
def limOrd (x : I → G × Shtuka Cl n) (l : Wall n) : ℝ :=
  if h : (∀ᶠ i in 𝒰, Roots.log (x i).2.base ≠ 0) ∧ ∃ c, Tendsto (fun i => l.ord (x i).2) 𝒰 (𝓝 c) then h.2.choose else 0

theorem limOrd_eq {c} (o : ∀ᶠ i in 𝒰, Roots.log (x i).2.base ≠ 0) (h : Tendsto (fun i => l.ord (x i).2) 𝒰 (𝓝 c)) : limOrd 𝒰 x l = c := by
  rw [limOrd, dite_eq_left ⟨o, c, h⟩]; exact tendsto_nhds_unique (Exists.choose_spec (p := fun c => Tendsto _ _ (𝓝 c)) ⟨c, h⟩) h

theorem limOrd_coord (x : I → G × Shtuka Cl n) (k) : IsLeast (Set.range fun j => limOrd 𝒰 x (.coord k j)) 0 := by
  by_cases o : ∀ᶠ i in 𝒰, Roots.log (x i).2.base ≠ 0
  swap; · simp [limOrd, o]
  have h := o.mono fun _ o => Wall.isGreatest_abs o k
  obtain ⟨j, e⟩ := Ultrafilter.eventually_exists_iff.1 (h.mono fun _ => And.left)
  refine ⟨⟨j, limOrd_eq o (tendsto_const_nhds.congr' (e.mono fun _ e => by simp only [Wall.ord, e]; simp))⟩, Set.forall_mem_range.2 fun j => ?_⟩
  unfold limOrd; split_ifs with c
  exacts [ge_of_tendsto c.2.choose_spec (h.mono fun _ h => neg_nonneg.2 (Real.logb_nonpos Limit.one_lt (by simp) (h.2 ⟨j, rfl⟩))), le_rfl]

variable (𝒰) in
def limMetric (v : SL(n, ℚ_[ℓ]) × (Fin 2 → Fin n → ℝ)) (k : Fin 2) (x : I → G × Shtuka Cl n) : ℝ := ⨆ j, v.2 k j - limOrd 𝒰 x (v.1 • .coord k j)

theorem limMetric_gauss : limMetric (G := G) (n := n) 𝒰 (1, 0) = 0 := funext₂ fun k x =>
  let ⟨⟨j, e⟩, h⟩ := limOrd_coord (𝒰 := 𝒰) x k
  IsGreatest.csSup_eq ⟨⟨j, by simpa using e⟩, Set.forall_mem_range.2 fun j => by simpa using h ⟨j, rfl⟩⟩

theorem Avoids.mono {W'} (h : Avoids 𝒰 W x) (s : W' ⊆ W) : Avoids 𝒰 W' x := fun l m => h l (s m)
theorem Avoids.pos (h : Avoids 𝒰 W x) (m : l ∈ W) : ∀ᶠ i in 𝒰, (0 : ℝ) < l.abs (x i).2 := let ⟨_, p, h⟩ := h l m; h.mono fun _ => p.trans_le

theorem Limit.exists_entry_le {r : ℝ} (h : r < 1) (C : ℝ≥0) :
    ∃ R < 1, ∀ (z : Shtuka Cl n) (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]), ‖z.entry‖ ≤ r → (∀ i j, ‖a i j‖₊ ≤ C) → ‖(a • z).entry‖ ≤ R ∧ ‖(z.translate a).entry‖ ≤ R := by
  obtain ⟨B, -, b⟩ := Roots.exists_height_le Cl h
  obtain ⟨R, l, k⟩ := Roots.exists_norm_le Cl (C * B)
  refine ⟨R, l, fun z a p q => ?_⟩
  simp only [pi_norm_le_iff_of_nonempty, Shtuka.entry_smul, Shtuka.site_apply, Shtuka.entry_translate]
  constructor <;> exact fun i j => k _ (Roots.height_sum_le fun _ _ => by grw [Roots.height_smul, q, b _ ((z.norm_entry_le ..).trans p)])

protected theorem Proper.shift [IsTopologicalGroup G] (g) : Proper 𝒰 𝔸 x → Proper 𝒰 𝔸 fun i => shift g (x i)
  | ⟨⟨_, c, m⟩, ⟨_, l, h⟩, b⟩ =>
    let ⟨C, k⟩ := Finite.exists_le fun j : Fin n × Fin n => ‖g.2.1 j.1 j.2‖₊
    let ⟨R, l, e⟩ := Limit.exists_entry_le l C
    ⟨⟨_, c.image (continuous_mul_const g.1), m.mono fun _ => Set.mem_image_of_mem _⟩, ⟨R, l, h.mono fun _ h => (e _ _ h fun i j => k (i, j)).2⟩,
      by simpa [shift, Shtuka.base_translate]⟩

namespace Based
variable (B : Based 𝒰 𝔸 t) (p : Proper 𝒰 𝔸 x)
include B p

theorem off : ∀ᶠ i in 𝒰, Roots.log (x i).2.base ≠ 0 := by filter_upwards [B.log_ne, p.base] with _ h using h _

theorem tendsto_size (k) : Tendsto (fun i => sideSize (x i).2.base.size k) 𝒰 (𝓝 (sideSize t k)) := by
  unfold sideSize; split; exacts [tendsto_const_nhds, B.size p.base]

variable (a : Avoids 𝒰 W x)
include a

theorem le_ord (m : l ∈ W) : ∀ᶠ i in 𝒰, -(sideSize t l.side * Real.logb ℓ ‖l.form‖ + 1) ≤ l.ord (x i).2 := by
  filter_upwards [B.off p, a.pos m, ((B.tendsto_size p l.side).mul_const (Real.logb ℓ ‖l.form‖)).eventually_le_const (lt_add_one _)] with i o q h
  exact neg_le_neg (((Real.logb_le_logb_of_le Limit.one_lt q (Wall.abs_le o l)).trans_eq
    (Real.logb_rpow_eq_mul_logb_of_pos (norm_pos_iff.2 l.ne_zero))).trans h)

theorem tendsto_ord (m : l ∈ W) : Tendsto (fun i => l.ord (x i).2) 𝒰 (𝓝 (limOrd 𝒰 x l)) :=
  let ⟨δ, d, h⟩ := a l m
  have := tendsto_ultrafilterLimitMean_of_le ((B.le_ord p a m).mp (h.mono fun _ h k =>
    abs_le_max_abs_abs k (neg_le_neg (Real.logb_le_logb_of_le (x := δ) Limit.one_lt d h))))
  limOrd_eq (B.off p) this ▸ this

theorem ord_smul {c : ℚ_[ℓ]} (m : l ∈ W) (s : l'.side = l.side) (e : l'.form = c • l.form) :
    limOrd 𝒰 x l' = c.valuation * sideSize t l.side + limOrd 𝒰 x l := by
  have z : c ≠ 0 := left_ne_zero_of_smul (e ▸ l'.ne_zero)
  refine limOrd_eq (B.off p) ((((B.tendsto_size p _).const_mul _).add (B.tendsto_ord p a m)).congr' ?_)
  filter_upwards [B.off p, a.pos m] with i o q
  rw [Wall.ord, Wall.ord, Wall.abs_smul o s e, Real.logb_mul (by positivity) q.ne', Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Padic.norm_eq_zpow_neg_valuation z, ← Real.rpow_intCast, Real.logb_rpow Limit.pos Limit.one_lt.ne']
  push_cast; ring

theorem ord_add (m : l ∈ W) (m' : l' ∈ W) (m'' : l'' ∈ W) (s : l'.side = l.side) (s' : l''.side = l.side) (e : l''.form = l.form + l'.form) :
    min (limOrd 𝒰 x l) (limOrd 𝒰 x l') ≤ limOrd 𝒰 x l'' :=
  le_of_tendsto_of_tendsto ((B.tendsto_ord p a m).min (B.tendsto_ord p a m')) (B.tendsto_ord p a m'') <| (a.pos m'').mono fun i q => min_le_iff.2 <| by
    refine (le_max_iff.1 (Wall.abs_add_le s s' e (x i).2)).imp ?_ ?_ <;> exact fun h => neg_le_neg (Real.logb_le_logb_of_le Limit.one_lt q h)

theorem avoids_shift (g : G × SL(n, ℚ_[ℓ])) : Avoids 𝒰 ((g.2 • ·) ⁻¹' W) fun i => shift g (x i) := by
  intro l m
  obtain ⟨δ, d, h⟩ := a _ m
  obtain ⟨C, b⟩ := Finite.exists_le fun j : Fin n => (‖(g.2 • Wall.coord l.side j).form‖ ^ sideSize t l.side).toNNReal
  replace b (j) := ((tendsto_const_nhds.rpow (B.tendsto_size p l.side) (.inl (norm_ne_zero_iff.2 (Wall.ne_zero _)))).eventually_le_const
    ((Real.toNNReal_le_iff_le_coe.1 (b j)).trans_lt (lt_add_one _)))
  refine ⟨(C + 1)⁻¹ * δ, by positivity, ?_⟩
  filter_upwards [B.off p, h, eventually_all.2 b] with i o h b
  obtain ⟨c, -, e⟩ := Wall.abs_translate o g.2 l.side
  obtain ⟨j, k⟩ := (Wall.isGreatest_abs (z := (x i).2.translate g.2.1) (by simpa [Shtuka.base_translate]) l.side).1
  refine (mul_le_mul' ((inv_le_iff_one_le_mul₀ (by positivity)).2 (k.ge.trans ((e (.coord _ j) rfl).trans_le ?_))) h).trans (e l rfl).ge
  gcongr; exact (Wall.abs_le o _).trans (b j)

theorem ord_shift [IsTopologicalGroup G] {g : G × SL(n, ℚ_[ℓ])} (m : g.2 • l ∈ W) (c : ∀ j : Fin n, g.2 • Wall.coord l.side j ∈ W) :
    limOrd 𝒰 (fun i => shift g (x i)) l = limOrd 𝒰 x (g.2 • l) + limMetric 𝒰 (g.2, 0) l.side x := by
  have T {l} (m : g.2 • l ∈ W) := (B.tendsto_ord (p.shift g) (B.avoids_shift p a g) m).sub (B.tendsto_ord p a m)
  have e (j) := tendsto_nhds_unique_of_eventuallyEq (T m) (T (c j)) <| by
    filter_upwards [B.off p, a.pos m, a.pos (c j)] with i o u v
    obtain ⟨c, q, e⟩ := Wall.abs_translate o g.2 l.side
    simp [Wall.ord, shift, e l rfl, e (.coord l.side j) rfl, Real.logb_mul (NNReal.coe_pos.2 q).ne' u.ne', Real.logb_mul (NNReal.coe_pos.2 q).ne' v.ne']
  obtain ⟨⟨j, z⟩, h⟩ := limOrd_coord (𝒰 := 𝒰) (fun i => shift g (x i)) l.side
  rw [← sub_eq_iff_eq_add', eq_comm]
  refine IsGreatest.csSup_eq ⟨⟨j, ?_⟩, Set.forall_mem_range.2 fun j => ?_⟩ <;> rw [e j]
  exacts [sub_left_inj.2 z.symm, sub_le_sub_right (h ⟨j, rfl⟩) _]

end Based
end SteinbergForms.Filling
