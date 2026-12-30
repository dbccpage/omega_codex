import Gln.Reciprocity.FontaineMazur.Model.Limit.Module
import Gln.Reciprocity.FontaineMazur.Model.Volume
import Gln.Reciprocity.FontaineMazur.Model.VolumeProduct

noncomputable section

open Filter Topology Discrete ValuedModule RankModule MetricLattice NumberField IsDedekindDomain
open scoped Nat

namespace FontaineMazurTheory.Model.Tower

local notation "𝒰" => (Filter.hyperfilter ℕ : Filter ℕ)

variable (T : Tower) {ι κ : Type} [Fintype ι] [Fintype κ]

def Sums (a : T.Weights) (r : ℝ) : Prop := Tendsto (T.total a) 𝒰 (𝓝 r)

variable {T}

theorem total_le_total {a b : T.Weights} {k} (h : ∀ 𝔭 ∈ primeSupport (k ! : 𝓞 (T.F k)), a k 𝔭 ≤ b k 𝔭) :
    T.total a k ≤ T.total b k :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun 𝔭 mem =>
    mul_le_mul_of_nonneg_left (h 𝔭 mem) 𝔭.normalizedLogNorm_pos.le) (by positivity)

theorem abs_total_le_total {a b : T.Weights} {k}
    (h : ∀ 𝔭 ∈ primeSupport (k ! : 𝓞 (T.F k)), |a k 𝔭| ≤ b k 𝔭) : |T.total a k| ≤ T.total b k :=
  abs_le'.2 ⟨total_le_total fun 𝔭 mem => (abs_le'.1 (h 𝔭 mem)).1, le_of_eq_of_le
    (by simp [FieldTower.total, neg_div]) (total_le_total (a := -a) fun 𝔭 mem => (abs_le'.1 (h 𝔭 mem)).2)⟩

namespace Sums

variable {a b : T.Weights} {r s : ℝ}

theorem zero : T.Sums (fun _ _ => 0) 0 := tendsto_const_nhds.congr fun k => by simp [FieldTower.total]

theorem add (ha : T.Sums a r) (hb : T.Sums b s) : T.Sums (fun k 𝔭 => a k 𝔭 + b k 𝔭) (r + s) :=
  (Tendsto.add ha hb).congr fun k => by simp [FieldTower.total, mul_add, Finset.sum_add_distrib, add_div]

theorem sub (ha : T.Sums a r) (hb : T.Sums b s) : T.Sums (fun k 𝔭 => a k 𝔭 - b k 𝔭) (r - s) :=
  (Tendsto.sub ha hb).congr fun k => by simp [FieldTower.total, mul_sub, sub_div]

theorem mul (ha : T.Sums a r) {c : ℕ → ℝ} (hc : Tendsto c 𝒰 (𝓝 s)) : T.Sums (fun k 𝔭 => a k 𝔭 * c k) (r * s) :=
  (Tendsto.mul ha hc).congr fun k => by
    simp only [FieldTower.total, ← mul_assoc, ← Finset.sum_mul]; ring

theorem mul_left (ha : T.Sums a r) {c : ℕ → ℝ} (hc : Tendsto c 𝒰 (𝓝 s)) :
    T.Sums (fun k 𝔭 => c k * a k 𝔭) (s * r) := by simpa only [mul_comm] using ha.mul hc

theorem sum {a : ι → T.Weights} {r : ι → ℝ} (h : ∀ i, T.Sums (a i) (r i)) :
    T.Sums (fun k 𝔭 => ∑ i, a i k 𝔭) (∑ i, r i) := by
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simpa using zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem le (ha : T.Sums a r) (hb : T.Sums b s) (h : ∀ k 𝔭, a k 𝔭 ≤ b k 𝔭) : r ≤ s :=
  le_of_tendsto_of_tendsto' ha hb fun k => total_le_total fun 𝔭 _ => h k 𝔭

theorem eq (ha : T.Sums a r) (hb : T.Sums b s) (h : ∀ k 𝔭, a k 𝔭 = b k 𝔭) : r = s :=
  (ha.le hb fun k 𝔭 => (h k 𝔭).le).antisymm (hb.le ha fun k 𝔭 => (h k 𝔭).ge)

theorem abs_le (ha : T.Sums a r) (hb : T.Sums b s)
    (h : ∀ k, ∀ 𝔭 ∈ primeSupport (k ! : 𝓞 (T.F k)), |a k 𝔭| ≤ b k 𝔭) : |r| ≤ s :=
  le_of_tendsto_of_tendsto' (Tendsto.abs ha) hb fun k => abs_total_le_total (h k)

theorem exists_of_abs_le (hb : T.Sums b s) (h : ∀ k 𝔭, |a k 𝔭| ≤ b k 𝔭) : ∃ r, T.Sums a r :=
  ⟨_, Ultrafilter.tendsto_limUnder_of_norm_le _ (M := s + 1) <|
    (Tendsto.eventually_le_const (lt_add_one s) hb).mono fun k =>
      (abs_total_le_total fun 𝔭 _ => h k 𝔭).trans⟩

end Sums

variable (T) in
theorem sums_ord : T.Sums (fun k 𝔭 => 𝔭.nnord (k ! : 𝓞 (T.F k))) 0 := by
  have eq (k) : T.total (fun k 𝔭 => 𝔭.nnord (k ! : 𝓞 (T.F k))) k = Real.log k ! / 2 ^ k := by
    rw [FieldTower.total, ← meanLogAbs_eq_sum]
    simp [meanLogAbs_natCast]
  refine (squeeze_zero (fun k => ?_) (fun k => ?_)
    (tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two)).mono_left Nat.hyperfilter_le_atTop <;> rw [eq]
  · positivity
  · gcongr
    calc Real.log k ! ≤ Real.log (k ^ k) := Real.log_le_log (by positivity) (mod_cast k.factorial_le_pow)
      _ ≤ _ := by rw [Real.log_pow, sq]; gcongr; exact Real.log_le_self k.cast_nonneg

section

variable {a b : T.Weights} {δ η : T.Λ}

theorem isRep_neg (h : T.Rep a δ) : T.Rep (-a) (-δ) := by simpa using T.rep_smul (-1) h

theorem isRep_sub (ha : T.Rep a δ) (hb : T.Rep b η) : T.Rep (a - b) (δ - η) := by
  simpa only [sub_eq_add_neg] using T.rep_add ha (isRep_neg hb)

theorem isRep_zero : T.Rep 0 0 := by simpa using T.rep_smul 0 (T.exists_rep 0).choose_spec

theorem isRep_sup (ha : T.Rep a δ) (hb : T.Rep b η) : T.Rep (a ⊔ b) (δ ⊔ η) := by
  simpa only [neg_inf, neg_neg] using isRep_neg (T.rep_inf (isRep_neg ha) (isRep_neg hb))

theorem sums_size (h : T.Rep a δ) : T.Sums a (size δ) := T.tendsto_size h

theorem sums_norm (h : T.Rep a δ) : T.Sums (fun k 𝔭 => |a k 𝔭|) ‖δ‖ :=
  norm_eq_size_abs δ ▸ sums_size (isRep_sup h (isRep_neg h))

theorem exists_rep_ge {a : ι → T.Weights} {δ : ι → T.Λ} (h : ∀ i, T.Rep (a i) (δ i)) (η : T.Λ) :
    ∃ b, T.Rep b η ∧ ∀ i, δ i ≤ η → a i ≤ b := by
  suffices ∀ s : Finset ι, ∃ b, T.Rep b η ∧ ∀ i ∈ s, δ i ≤ η → a i ≤ b by simpa using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using T.exists_rep η
  | cons i s _ ih =>
    obtain ⟨b, hb, ge⟩ := ih
    simp only [Finset.forall_mem_cons]
    by_cases le : δ i ≤ η
    · exact ⟨a i ⊔ b, sup_eq_right.2 le ▸ isRep_sup (h i) hb, fun _ => le_sup_left,
        fun j hj le => (ge j hj le).trans le_sup_right⟩
    · exact ⟨b, hb, fun h => (le h).elim, ge⟩

end

variable (T) in
abbrev volumes (a : ι → T.Weights) (A : T.Family ι) : T.Weights := fun k 𝔭 =>
  volume ((T.model k).lattices 𝔭).toIntegralStructure (a · k 𝔭) (A k)

theorem exists_vol (δ : ι → T.Λ) (S : T.W.Sub ι) :
    ∃ r, ∀ a A, (∀ i, T.Rep (a i) (δ i)) → T.lim A = S → T.Sums (T.volumes a A) r := by
  have ex {a} (h : ∀ i, T.Rep (a i) (δ i)) (A) : ∃ r, T.Sums (T.volumes a A) r :=
    (Sums.sum fun i => sums_norm (h i)).exists_of_abs_le fun _ _ => abs_volume_le ..
  choose b hb using fun i => T.exists_rep (δ i)
  obtain ⟨B, rfl⟩ := T.lim_surjective S
  obtain ⟨r, hr⟩ := ex hb B
  refine ⟨r, fun a A ha eq => ?_⟩
  obtain ⟨s, hs⟩ := ex ha A
  have := (hs.sub hr).abs_le ((Sums.sum fun i => sums_norm (isRep_sub (ha i) (hb i))).add
    ((Sums.sum fun i => sums_norm (hb i)).mul (T.tendsto_dist A B))) fun k 𝔭 _ =>
      (abs_sub_le _ (T.volumes b A k 𝔭) _).trans
        (add_le_add (abs_volume_sub_le ..) (abs_volume_sub_le_sum_mul_dist ..))
  rwa [← show s = r by simpa [eq, sub_eq_zero] using this]

variable (T) in
@[irreducible] def vol (δ : ι → T.Λ) (S : T.W.Sub ι) : ℝ := (exists_vol δ S).choose

theorem sums_vol {a : ι → T.Weights} {δ : ι → T.Λ} (h : ∀ i, T.Rep (a i) (δ i)) (A : T.Family ι) :
    T.Sums (T.volumes a A) (T.vol δ (T.lim A)) := by
  unfold vol; exact (exists_vol δ _).choose_spec a A h rfl

variable (T) (δ δ' : ι → T.Λ) (S S' : T.W.Sub ι)

@[simp] theorem vol_bot : T.vol δ ⊥ = 0 := by
  choose a ha using fun i => T.exists_rep (δ i)
  simpa using (sums_vol ha fun _ => ⊥).eq .zero fun _ _ => volume_bot ..

@[simp] theorem vol_top : T.vol δ ⊤ = ∑ i, size (δ i) := by
  choose a ha using fun i => T.exists_rep (δ i)
  simpa using (sums_vol ha fun _ => ⊤).eq (.sum fun i => sums_size (ha i)) fun _ _ => volume_top ..

@[simp] theorem vol_zero : T.vol 0 S = 0 := by
  obtain ⟨A, rfl⟩ := T.lim_surjective S
  exact (sums_vol (fun _ => isRep_zero) A).eq .zero fun _ _ => volume_zero ..

theorem vol_add_const (η : T.Λ) : T.vol (δ · + η) S = T.vol δ S + size η * dim S := by
  choose a ha using T.exists_rep
  obtain ⟨A, rfl⟩ := T.lim_surjective S
  exact (sums_vol (fun i => T.rep_add (ha (δ i)) (ha η)) A).eq
    ((sums_vol (fun i => ha (δ i)) A).add ((sums_size (ha η)).mul (T.tendsto_dim A)))
    fun _ _ => volume_add_const ..

@[simp] theorem vol_const (η : T.Λ) : T.vol (fun _ => η) S = size η * dim S := by
  simpa using T.vol_add_const 0 S η

theorem abs_vol_sub_le : |T.vol δ S - T.vol δ' S| ≤ ∑ i, ‖δ i - δ' i‖ := by
  choose a ha using T.exists_rep
  obtain ⟨A, rfl⟩ := T.lim_surjective S
  exact ((sums_vol (fun i => ha (δ i)) A).sub (sums_vol (fun i => ha (δ' i)) A)).abs_le
    (.sum fun i => sums_norm (isRep_sub (ha (δ i)) (ha (δ' i)))) fun _ _ _ => abs_volume_sub_le ..

theorem abs_vol_sub_le_dist : |T.vol δ S - T.vol δ S'| ≤ (∑ i, ‖δ i‖) * dist S S' := by
  choose a ha using fun i => T.exists_rep (δ i)
  obtain ⟨A, rfl⟩ := T.lim_surjective S
  obtain ⟨B, rfl⟩ := T.lim_surjective S'
  exact ((sums_vol ha A).sub (sums_vol ha B)).abs_le
    ((Sums.sum fun i => sums_norm (ha i)).mul (T.tendsto_dist A B))
    fun _ _ _ => abs_volume_sub_le_sum_mul_dist ..

variable {S S'} in
theorem exists_nested (le : S' ≤ S) : ∃ A' A : T.Family ι, A' ≤ A ∧ T.lim A' = S' ∧ T.lim A = S := by
  obtain ⟨A, rfl⟩ := T.lim_surjective S
  obtain ⟨B, rfl⟩ := T.lim_surjective S'
  exact ⟨B, fun k => A k ⊔ B k, fun _ => le_sup_right, rfl, by rwa [lim_sup, sup_eq_left]⟩

variable {δ δ'} in
theorem vol_sub_mono (le : δ ≤ δ') : Monotone fun S => T.vol δ' S - T.vol δ S := fun S' S h => by
  choose a ha using fun i => T.exists_rep (δ i)
  choose b hb ge using fun i => exists_rep_ge ha (δ' i)
  obtain ⟨A', A, nested, rfl, rfl⟩ := T.exists_nested h
  exact ((sums_vol hb A').sub (sums_vol ha A')).le ((sums_vol hb A).sub (sums_vol ha A))
    fun k 𝔭 => volume_sub_mono _ (fun i => ge i i (le i) k 𝔭) (nested k)

@[simp] theorem vol_move (g) : T.vol δ ((T.move g).app S) = T.vol δ S := by
  choose a ha using fun i => T.exists_rep (δ i)
  obtain ⟨A, rfl⟩ := T.lim_surjective S
  rw [move_lim]
  exact (sums_vol ha _).eq (sums_vol ha A) fun k 𝔭 =>
    volume_app _ ((T.model k).lattices 𝔭).isEquivariant (.ofLocalPerm (g k)) _ _

@[simp] theorem vol_perm (g) : T.vol δ ((T.perm g).app S) = T.vol δ S := T.vol_move δ S _

@[simp] theorem vol_rename (f) : T.vol δ ((T.rename f).app S) = T.vol δ S := by
  obtain ⟨g, h⟩ := T.exists_rename_eq_move f S
  rw [h, vol_move]

theorem vol_pi {μ : κ → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι) (S : ∀ j, T.W.Sub (μ j)) :
    T.vol δ (Sub.pi e S) = ∑ j, T.vol (fun i => δ (e ⟨j, i⟩)) (S j) := by
  choose a ha using fun i => T.exists_rep (δ i)
  choose A hA using fun j => T.lim_surjective (S j)
  obtain rfl := funext hA
  rw [← lim_pi]
  exact (sums_vol ha _).eq (.sum fun j => sums_vol (fun i => ha (e ⟨j, i⟩)) (A j)) fun _ _ => volume_pi ..

theorem vol_diagonal [Nonempty ι] (S : T.W.Sub Unit) :
    T.vol δ (S.map (.of fun _ _ => 1)) = size (Finset.univ.inf' Finset.univ_nonempty δ) * dim S := by
  choose a ha using fun i => T.exists_rep (δ i)
  obtain ⟨A, rfl⟩ := T.lim_surjective S
  have inf (s : Finset ι) (h : s.Nonempty) : T.Rep (s.inf' h a) (s.inf' h δ) := by
    induction h using Finset.Nonempty.cons_induction with
    | singleton i => exact ha i
    | cons i s _ h ih => simpa only [Finset.inf'_cons h] using T.rep_inf (ha i) ih
  rw [Sub.map, ← lim_bot, ← lim_mapSup]
  refine (sums_vol ha _).eq ((sums_size (inf _ _)).mul (T.tendsto_dim A)) fun k 𝔭 => ?_
  rw [← volume_diagonal ((T.model k).lattices 𝔭).toIntegralStructure (k := (a · k 𝔭))]
  · dsimp only [volumes, Sub.map]; congr 2; ext; simp
  · simp only [Finset.inf'_apply]
    obtain ⟨i, -, h⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty (a · k 𝔭)
    exact ⟨⟨i, h.symm⟩, Set.forall_mem_range.2 fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩

variable {S S'} in
theorem vol_mul (η : κ → T.Λ) (le : S' ≤ S) (U : T.W.Sub κ) :
    T.vol (fun p : ι × κ => δ p.1 + η p.2) (T.mul S' ⊤ ⊔ T.mul S U) =
      (Fintype.card κ - dim U) * T.vol δ S' + dim U * T.vol δ S +
        dim S' * ∑ j, size (η j) + (dim S - dim S') * T.vol η U := by
  choose a ha using fun i => T.exists_rep (δ i)
  choose b hb using fun j => T.exists_rep (η j)
  obtain ⟨A', A, nested, rfl, rfl⟩ := T.exists_nested le
  obtain ⟨B, rfl⟩ := T.lim_surjective U
  rw [← lim_top, mul_lim, mul_lim, ← lim_sup, ← sub_eq_zero, ← abs_nonpos_iff]
  have d {ι} [Fintype ι] := T.tendsto_dim (ι := ι)
  exact (((sums_vol (fun p : ι × κ => T.rep_add (ha p.1) (hb p.2)) _).sub
    (((((sums_vol ha A').mul_left ((d B).const_sub _)).add ((sums_vol ha A).mul_left (d B))).add
      ((Sums.sum fun j => sums_size (hb j)).mul_left (d A'))).add
      ((sums_vol hb B).mul_left ((d A).sub (d A'))))).abs_le (T.sums_ord.mul_left tendsto_const_nhds)
    fun k 𝔭 mem => abs_volume_product_le (T.isGood k) mem (a · k 𝔭) (b · k 𝔭) (nested k) (B k)).trans_eq
    (mul_zero _)

end FontaineMazurTheory.Model.Tower
