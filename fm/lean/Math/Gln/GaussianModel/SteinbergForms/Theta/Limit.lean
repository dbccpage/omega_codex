import Gln.GaussianModel.SteinbergForms.Theta.KernelFormula
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {I J α β ι A : Type} {𝒰 : Ultrafilter I} {k : Lin} {K : I → Lin} [Tensor k] [∀ i, Tensor (K i)] {S : Set Site} {d : ℕ} {c ε : ℝ}

namespace Config

variable (𝒰) in
def IsLimit (c : ∀ i, Config (K i) J) (C : Config (FieldUltraproduct 𝒰 K) J) : Prop := ∃ g : I → _root_.Equiv.Perm Site,
  (∀ i, ((c i).move (g i)).sites ⊆ C.sites) ∧ ∀ a, C.ker a = Maass.ulim 𝒰 fun i => ((c i).move (g i)).ker a

theorem hasLim {c : ∀ i, Config (K i) J} (s : S.Countable) (h : ∀ i, (c i).sites ⊆ S) (a) : HasLim fun i => (c i).ker a :=
  .of_on s fun i => On.mono ((c i).on a) (h i)

variable (𝒰) in
@[simps] def ultralimitOn (c : ∀ i, Config (K i) J) (s : S.Countable) (h : ∀ i, (c i).sites ⊆ S) : Config (FieldUltraproduct 𝒰 K) J :=
  ⟨S, s, fun a => Maass.ulim 𝒰 fun i => (c i).ker a, fun a => have := hasLim s h a; on_ultralimit (.of_forall fun i => On.mono ((c i).on a) (h i))⟩

theorem isLimit_ultralimitOn (c : ∀ i, Config (K i) J) (s : S.Countable) (h) : IsLimit 𝒰 c (ultralimitOn 𝒰 c s h) := ⟨1, by simpa using h, by simp⟩

variable (𝒰) in
theorem exists_isLimit (c : ∀ i, Config (K i) J) : ∃ C, IsLimit 𝒰 c C := by
  obtain ⟨u, inj, -⟩ := Site.exists_new ℕ Set.countable_empty
  have key (i : I) : ∃ g, ((c i).move g).sites ⊆ Set.range u := by
    obtain ⟨f, h⟩ := Set.countable_iff_exists_injOn.1 (c i).countable
    exact (Site.exists_extend (c i).countable (inj.comp_injOn h)).imp fun g e => Set.image_subset_iff.2 fun s m => ⟨_, (e s m).symm⟩
  choose g h using key
  exact ⟨ultralimitOn 𝒰 _ (Set.countable_range u) h, g, h, fun _ => rfl⟩

variable (𝒰) in
def ulim (c : ∀ i, Config (K i) J) : Config (FieldUltraproduct 𝒰 K) J := (exists_isLimit 𝒰 c).choose

theorem isLimit_ultralimit (c : ∀ i, Config (K i) J) : IsLimit 𝒰 c (ulim 𝒰 c) := (exists_isLimit 𝒰 c).choose_spec

namespace IsLimit
section
variable {c : ∀ i, Config (K i) J} {C : Config (FieldUltraproduct 𝒰 K) J}

theorem comap (h : IsLimit 𝒰 c C) (p : α → J) : IsLimit 𝒰 (fun i => (c i).comap p) (C.comap p) := h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

theorem move (h : IsLimit 𝒰 c C) (u) : IsLimit 𝒰 c (C.move u) := by
  obtain ⟨g, s, e⟩ := h
  have := hasLim C.countable s
  refine ⟨fun i => u * g i, ?_⟩
  simp only [← move_move]
  exact ⟨fun i => Set.image_mono (s i), fun a => by rw [move_ker, e, ← ultralimit_perm]; rfl⟩

theorem tensor [Countable β] {c : ∀ i, β → Config (K i) J} {C : β → Config (FieldUltraproduct 𝒰 K) J} (h : ∀ b, IsLimit 𝒰 (c · b) (C b)) :
    IsLimit 𝒰 (fun i => tensor (c i)) (tensor C) := by
  obtain ⟨u, a, t⟩ := exists_tensor C
  choose g s e using fun b => (h b).move (u b)
  choose v k using fun i => Apart.exists_eq (c := c i) (g := (g · i)) fun b b' n => (a n).mono (s b i) (s b' i)
  refine ⟨v, ?_⟩
  simp only [k, t]
  exact ⟨fun i => Set.iUnion_mono (s · i), fun a => e a.1 a.2⟩
end

variable [Finite α]

theorem tendsto_count {c : ∀ i, Config (K i) α} {C} (h : IsLimit 𝒰 c C) (Y : ∀ i, α → (K i).Sub Unit) [∀ a, HasLim (Y · a)] :
    Tendsto (fun i => (c i).count (Y i)) 𝒰 (𝓝 (C.count fun a => Maass.ulim 𝒰 (Y · a))) := by
  choose S s o using fun a => HasLim.exists_on (Y · a)
  have o a i := On.mono (o a i) (Set.subset_iUnion S a)
  obtain ⟨u, d⟩ := C.exists_disjoint (Set.countable_iUnion s)
  obtain ⟨g, l, e⟩ := h.move u
  have := hasLim (C.move u).countable l
  rw [count_eq_move (off_of_disjoint d fun a => on_ultralimit (.of_forall (o a)))]
  simp only [fun i => count_eq_move (off_of_disjoint (d.mono_left (l i)) (o · i)), sol, e, ← ultralimit_sup]
  rw [← ultralimit_inter fun i a => ((c i).move (g i)).ker a ⊔ Y i a]
  exact tendsto_rk_ultralimit 𝒰 _

theorem tendsto_rk {c : ∀ i, Config (K i) J} {C} (h : IsLimit 𝒰 c C) (a) : Tendsto (fun i => rk ((c i).ker a)) 𝒰 (𝓝 (rk (C.ker a))) := by
  simpa only [rk_ker, ultralimit_bot] using (h.comap fun _ : Unit => a).tendsto_count fun _ _ => ⊥

theorem below {c c' : ∀ i, Config (K i) α} {C C'} (h : IsLimit 𝒰 c C) (h' : IsLimit 𝒰 c' C') (b : ∀ δ > ε, ∀ᶠ i in 𝒰, (c i).Below (c' i) δ) : C.Below C' ε := fun Y => by
  choose X _ e using fun a => exists_ultralimit_eq (Y a)
  rw [← funext e, ← sub_le_iff_le_add']
  exact le_of_forall_gt_imp_ge_of_dense fun δ l => le_of_tendsto ((h.tendsto_count fun i a => X a i).sub (h'.tendsto_count fun i a => X a i))
    ((b δ l).mono fun i b => sub_le_iff_le_add'.2 (b _))

theorem equiv {c c' : ∀ i, Config (K i) J} {C C'} (h : IsLimit 𝒰 c C) (h' : IsLimit 𝒰 c' C') (b : ∀ᶠ i in 𝒰, (c i).Equiv (c' i)) : C.Equiv C' := fun α _ p Y => by
  choose X _ e using fun a => exists_ultralimit_eq (Y a)
  rw [← funext e]
  exact tendsto_nhds_unique_of_eventuallyEq ((h.comap p).tendsto_count fun i a => X a i) ((h'.comap p).tendsto_count fun i a => X a i) (b.mono fun _ b => b p _)

variable {c : ∀ i, Config (K i) (Option α)} {C : Config (FieldUltraproduct 𝒰 K) (Option α)} (h : IsLimit 𝒰 c C) (Y : ∀ i, α → (K i).Sub Unit) [∀ a, HasLim (Y · a)]
  (Z : ∀ i, (K i).Sub Unit) [HasLim Z]
include h

theorem tendsto_countIn : Tendsto (fun i => (c i).countIn (Y i) (Z i)) 𝒰 (𝓝 (C.countIn (fun a => Maass.ulim 𝒰 (Y · a)) (Maass.ulim 𝒰 Z))) := by
  have (a : Option α) : HasLim fun i => a.elim (Z i) (Y i) := by cases a <;> dsimp <;> infer_instance
  unfold countIn; convert h.tendsto_count fun i a => a.elim (Z i) (Y i) with a; cases a <;> rfl

theorem fills (f : ∀ᶠ i in 𝒰, (c i).Fills (Y i) (Z i)) : C.Fills (fun a => Maass.ulim 𝒰 (Y · a)) (Maass.ulim 𝒰 Z) := by
  simpa only [Fills, mass, ultralimit_bot] using tendsto_nhds_unique_of_eventuallyEq (h.tendsto_countIn Y Z)
    ((h.tendsto_countIn Y fun _ => ⊥).add (((h.tendsto_rk none).const_sub 1).mul (tendsto_rk_ultralimit 𝒰 Z))) f

theorem span_le [∀ i, Complete (K i)] (f : ∀ᶠ i in 𝒰, (c i).span (Y i) ≤ Z i) : (C.span fun a => Maass.ulim 𝒰 (Y · a)) ≤ Maass.ulim 𝒰 Z := by
  simp only [Config.span_le] at f ⊢
  simpa only [ultralimit_top₂] using tendsto_nhds_unique_of_eventuallyEq (h.tendsto_countIn Y Z) (h.tendsto_countIn Y fun _ => ⊤) f

end Config.IsLimit

variable (𝒰) in
def Family.ulim (x : ∀ i, Family (K i) A) : Family (FieldUltraproduct 𝒰 K) A := fun w => .ulim 𝒰 (x · w)

variable (𝒰) in
def Family.IsLimit (x : ∀ i, Family (K i) A) (X : Family (FieldUltraproduct 𝒰 K) A) : Prop := ∀ w > 0, Config.IsLimit 𝒰 (x · w) (X w)

theorem Family.isLimit_ultralimit (x : ∀ i, Family (K i) A) : Family.IsLimit 𝒰 x (.ulim 𝒰 x) := fun _ _ => Config.isLimit_ultralimit _

theorem Test.tendsto_count (T : Test k ι A) (j : ∀ i, SitedFieldEmbedding k (K i)) {x : ∀ i, ι → Family (K i) A} {X : ι → Family _ A} (h : ∀ l, Family.IsLimit 𝒰 (x · l) (X l)) :
    Tendsto (fun i => T.count (j i) (x i)) 𝒰 (𝓝 (T.count (.ulim 𝒰 j) X)) :=
  ((Config.IsLimit.tensor (c := fun i b => x i (T.label b) (T.degree b)) fun b => h _ _ (T.degree_pos b)).comap _).tendsto_count fun i a => j i (T.mark a)

namespace Family.IsLimit
variable [∀ i, Complete (K i)] {x : ∀ i, Family (K i) A} {X : Family (FieldUltraproduct 𝒰 K) A} (h : Family.IsLimit 𝒰 x X) {p : Pattern k A} {j : ∀ i, SitedFieldEmbedding k (K i)}

theorem _root_.SteinbergForms.Theta.Pattern.hasLim_of_on (p : Pattern k A) (j : ∀ i, SitedFieldEmbedding k (K i)) {Z : ∀ i, (K i).Sub Unit}
    (h : ∀ i S, (p.map (j i)).In (On S) → On S (Z i)) : HasLim Z :=
  let ⟨S, s, o⟩ := p.exists_on; .of_on s fun i => h i S ⟨fun _ => (j i).on (o.mark _), fun _ => (j i).on (o.label _)⟩

instance : HasLim fun i => (p.map (j i)).value (x i) := p.hasLim_of_on j fun _ _ => Pattern.on_value _

instance (t) : HasLim fun i => (p.map (j i)).step (x i) t := p.hasLim_of_on j fun _ _ o => Pattern.on_step _ o.mark t

include h

omit [∀ i, Complete (K i)] in
variable (p j) in
theorem config {t : ℝ} (z : 0 ≤ t) (ν) : Config.IsLimit 𝒰 (J := Option (Fin p.n)) (fun i => (p.map (j i)).config (x i) t ν) ((p.map (.ulim 𝒰 j)).config X t ν) :=
  (h _ (add_pos_of_pos_of_nonneg p.degree_pos z)).comap _

variable (r : ∀ᶠ i in 𝒰, (p.map (j i)).Regular (x i) d c)
include r

theorem regular : (p.map (.ulim 𝒰 j)).Regular X d c := by
  have c0 := r.exists.choose_spec.pos
  refine ⟨c0, fun z a b => ge_of_tendsto (((h.config p j z _).tendsto_rk none).const_sub 1) (r.mono fun _ r => r.mass z a b), fun {s t ν ν'} z a b u v => ?_⟩
  have : 0 < t - s := pos_of_mul_pos_right (a.trans_le u) c0.le
  let Z i := ((p.map (j i)).config (x i) s ν).span (p.map (j i)).mark
  have : HasLim Z := p.hasLim_of_on j fun _ _ o => Config.on_span _ o.mark
  exact ((h.config p j (t := t) (by linarith) ν').fills (fun i a => j i (p.mark a)) Z (r.mono fun _ r => r.fills z a b u v)).anti
    ((h.config p j z ν).span_le (fun i a => j i (p.mark a)) Z (.of_forall fun _ => le_rfl))

theorem ultralimit_step_le_step {s t : ℝ} (z : 0 ≤ s) (l : s < t) : (Maass.ulim 𝒰 fun i => (p.map (j i)).step (x i) s) ≤ (p.map (.ulim 𝒰 j)).step X t := by
  have R := h.regular r
  obtain ⟨u, a, b⟩ := exists_between l
  obtain ⟨ν, v, w⟩ := exists_between (lt_min (mul_pos R.pos (sub_pos.2 a)) (mul_pos R.pos (sub_pos.2 b)))
  rw [lt_min_iff] at w
  exact (((h.config p j (z.trans a.le) ν).fills (fun i a => j i (p.mark a)) _ (r.mono fun _ r => r.fills_step v w.1.le)).le_span
    (R.mass_pos (z.trans a.le) v (by nlinarith [R.pos]))).trans (R.span_le_step (z.trans a.le) v w.2)

theorem step_le_ultralimit_step {s t : ℝ} (z : 0 ≤ s) (l : s < t) : (p.map (.ulim 𝒰 j)).step X s ≤ Maass.ulim 𝒰 fun i => (p.map (j i)).step (x i) t := by
  have R := h.regular r
  obtain ⟨u, a, b⟩ := exists_between l
  obtain ⟨ν, v, w⟩ := exists_between (lt_min (mul_pos R.pos (sub_pos.2 a)) (mul_pos R.pos (sub_pos.2 b)))
  rw [lt_min_iff] at w
  exact ((R.fills_step v w.1.le).le_span (R.mass_pos (z.trans a.le) v (by nlinarith [R.pos]))).trans
    ((h.config p j (z.trans a.le) ν).span_le (fun i a => j i (p.mark a)) _ (r.mono fun _ r => r.span_le_step (z.trans a.le) v w.2))

theorem value : (p.map (.ulim 𝒰 j)).value X = Maass.ulim 𝒰 fun i => (p.map (j i)).value (x i) := eq_of_forall_dist_le fun ε e => by
  obtain ⟨n, l⟩ := exists_nat_gt (8 / ε)
  have n0 : (0 : ℝ) < n := lt_trans (by positivity) l
  have : NeZero n := ⟨mod_cast n0.ne'⟩
  have := p.slack_pos
  have lo (k : Fin n) : p.slack * (k / n) < p.param k := by unfold Pattern.param; gcongr; simp
  have hi (k : Fin n) : p.param k < p.slack * ((k + 2) / n) := by unfold Pattern.param; gcongr; simp
  have a := (p.map (.ulim 𝒰 j)).dist_mix_of_le (I := fun k : Fin n => Maass.ulim 𝒰 fun i => (p.map (j i)).step (x i) (p.param k))
    (fun _ => let ⟨_, _, _, _, d, a, l⟩ := p.apart
      Label.In.off_of_disjoint (fun V => (SitedFieldEmbedding.ulim 𝒰 j).on (l V)) d (on_ultralimit (.of_forall fun i => Pattern.on_step (p := p.map (j i)) _ (fun b => (j i).on (a b)) _)))
    (fun k => h.ultralimit_step_le_step r (p.param_pos k).le (hi k)) fun k => h.step_le_ultralimit_step r (s := p.slack * (k / n)) (by positivity) (lo k)
  have b i := (p.map (j i)).dist_mix_of_le (I := fun k : Fin n => (p.map (j i)).step (x i) (p.param k)) (fun _ => (p.map (j i)).off_step _ _)
    (fun k => Pattern.step_mono _ _ (hi k).le) fun k => Pattern.step_mono _ _ (lo k).le
  simp only [Maass.Partition.mix, Pattern.slots_map, pow_unit, SitedFieldEmbedding.ultralimit_apply] at a b
  have b := dist_ultralimit_le (𝒰 := 𝒰) (.of_forall b)
  simp only [ultralimit_finsetSup, ultralimit_inf] at b
  have := (div_lt_comm₀ e n0).1 l
  exact (dist_triangle_left ..).trans ((add_le_add a b).trans (by rw [← add_div]; linarith))

end SteinbergForms.Theta.Family.IsLimit
