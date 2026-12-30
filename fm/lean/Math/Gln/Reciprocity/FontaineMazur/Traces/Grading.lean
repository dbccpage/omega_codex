import Gln.Reciprocity.FontaineMazur.Traces.Readings.ReadingsAndNoises
import Gln.Reciprocity.FontaineMazur.Traces.Subgroups

noncomputable section

open Finset Real CatZeroCone EuclideanCone

namespace FontaineMazurTheory.Traces.Model

variable (M : Model) {ℓ n : ℕ} [Fact ℓ.Prime] {V ι σ : Type} [AddCommGroup V]
  [Module (ZMod (ℓ ^ n)) V] [Finite V] [Fintype ι] [DecidableEq ι] [Fintype σ] (S : Digits ℓ n)
  {f : ∀ p, M.Place p → σ → V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)} {F : ∀ p, M.Place p → σ → V}
  {pos : ∀ p, M.Place p → σ → ι} {w b X : ℝ}

theorem norm_barycentre_reading_sq_le (hb : 0 < b) (hX : 0 < X)
    (dual : ∀ p v, IsDual (f p v) (F p v)) (injective : ∀ p v, Function.Injective (pos p v))
    (e : ι → V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n))
    (onto : ∀ z : ι → ZMod (ℓ ^ n), (∀ i, z i ∈ S.primePowerIdeal₂) → ∃ x, ∀ i, e i x = z i)
    (near : ∀ p v a, ∃ μ : ι → ZMod (ℓ ^ n),
      f p v a = e (pos p v a) + (ℓ : ZMod (ℓ ^ n)) • ∑ i, μ i • e i) :
    ‖M.barycentre (fun p v => M.info (S.reading (f p v))) w b X‖ ^ 2 ≤
      (∑ i, (M.integral (window w X) fun p v => if ∃ a, pos p v a = i then 1 else 0) ^ 2) *
        S.logCardTops := by
  let E : V →+ ι → ZMod (ℓ ^ n) := (LinearMap.pi e).toAddMonoidHom
  let A (j : ℕ) (s : Finset ι) := (divisible ℓ n j s).comap E
  let C (p) (v : M.Place p) := A S.k ∅ ⊓ (LinearMap.pi (f p v)).toAddMonoidHom.ker
  have memA (j x) : x ∈ A j ∅ ↔ ∀ i, (ℓ : ZMod (ℓ ^ n)) ^ j ∣ e i x := mem_divisible_empty
  have memC (p v x) : x ∈ C p v ↔ x ∈ A S.k ∅ ∧ ∀ a, f p v a x = 0 := and_congr .rfl funext_iff
  have close (p v a) {j x} (h : ∀ i, (ℓ : ZMod (ℓ ^ n)) ^ j ∣ e i x) :
      (ℓ : ZMod (ℓ ^ n)) ^ (j + 1) ∣ f p v a x - e (pos p v a) x := by
    obtain ⟨μ, hμ⟩ := near p v a
    simpa [hμ, pow_succ'] using
      mul_dvd_mul_left (ℓ : ZMod (ℓ ^ n)) (dvd_sum (s := univ) fun i _ => (h i).mul_left (μ i))
  have divides (p v a) {j x} (h : x ∈ A j ∅) : (ℓ : ZMod (ℓ ^ n)) ^ j ∣ f p v a x :=
    (dvd_sub_left (h.1 _)).1 ((pow_dvd_pow _ j.le_succ).trans (close p v a h.1))
  have along (p v) {c : ZMod (ℓ ^ n)} {z : σ → ZMod (ℓ ^ n)} (h : ∀ a, c ∣ z a) (i) :
      c ∣ e i (∑ a, z a • F p v a) := by
    simpa using dvd_sum (s := univ) fun a _ => (h a).mul_right (e i (F p v a))
  have single {c d : ZMod (ℓ ^ n)} (h : d ∣ c) (i k : ι) : d ∣ (Pi.single i c : ι → _) k := by
    by_cases eq : k = i <;> simp [eq, h]
  have lift {c : ZMod (ℓ ^ n)} (h : (ℓ : ZMod (ℓ ^ n)) ^ S.k ∣ c) (i) : ∃ x, E x = Pi.single i c :=
    (onto _ fun k => S.mem_primePowerIdeal_iff_pow_dvd.2 (single h i k)).imp fun _ => funext
  have add (p v) : M.info (S.reading (f p v)) ∔ M.infoMod (A S.k ∅) = M.infoMod (C p v) := by
    have same (x y : V) : (x : V ⧸ C p v) = y ↔
        S.reading (f p v) x = S.reading (f p v) y ∧ (x : V ⧸ A S.k ∅) = y := by
      rw [QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.eq_iff_sub_mem, memC, and_comm, funext_iff]
      refine and_congr_left fun h => forall_congr' fun a => ?_
      have := S.top_add_of_mem_highDigitSet (f p v a y) (S.mem_primePowerIdeal_iff_pow_dvd.2 (divides p v a h))
      rw [← map_add, add_sub_cancel] at this
      rw [Digits.reading, Digits.reading, this, add_eq_left]
    refine (M.info_eq_coneAdd ⟨fun x y => ?_,
      (isUniform_mk (C p v)).congr fun x y => by rw [same, Prod.mk.injEq]⟩ same).symm
    have mem (a) : (S.reading (f p v) x - S.reading (f p v) y) a ∈ S.primePowerIdeal₂ :=
      S.primePowerIdeal₂.sub_mem (S.top_mem _) (S.top_mem _)
    exact ⟨_, (S.reading_add_sum_of_mem_tops (dual p v) y mem).trans (add_sub_cancel ..),
      QuotientAddGroup.mk_add_of_mem _ ((memA ..).2 (along p v fun a => S.mem_primePowerIdeal_iff_pow_dvd.1 (mem a)))⟩
  have piece (j) (hj : S.k ≤ j) (_ : j < n) (s i) (_ : i ∉ s) :
      M.IsPiece ℓ C (fun p v => ∃ a, pos p v a = i) (A j (insert i s)) (A j s) := by
    refine ⟨fun x hx => (mem_divisible_insert.1 hx).1, ?_, ?_, fun p v other x hx => ?_⟩
    · obtain ⟨g, hg⟩ := lift (pow_dvd_pow _ hj) i
      exact ⟨g, fun x hx => by
        simpa only [A, AddSubgroup.mem_comap, map_sub, map_nsmul, hg] using exists_figure hx i⟩
    · rintro p v ⟨a, rfl⟩ x hx mem
      have := close p v a hx.1
      rw [((memC ..).1 mem).2, zero_sub, dvd_neg] at this
      exact mem_divisible_insert.2 ⟨hx, this⟩
    obtain ⟨y, hy⟩ := lift ((pow_dvd_pow _ hj).trans (hx.1 i)) i
    have value (k) : e k y = (Pi.single i (E x i) : ι → _) k := congrFun hy k
    have low (k) : (ℓ : ZMod (ℓ ^ n)) ^ j ∣ e k y := value k ▸ single (hx.1 i) i k
    have high := along p v (c := (ℓ : ZMod (ℓ ^ n)) ^ (j + 1)) (z := fun a => f p v a y) fun a => by
      simpa [value, not_exists.1 other a] using close p v a low
    refine ⟨y - ∑ a, f p v a y • F p v a, (memC ..).2 ⟨sub_mem ?_ ?_, fun a => ?_⟩, ?_⟩
    · exact (memA ..).2 fun k => (pow_dvd_pow _ hj).trans (low k)
    · exact (memA ..).2 fun k => (pow_dvd_pow _ (by omega)).trans (high k)
    · rw [map_sub, (dual p v).apply_sum, sub_self]
    · rw [← sub_add]
      refine add_mem ?_ (mem_divisible_of_dvd high)
      simpa only [A, AddSubgroup.mem_comap, map_sub, hy] using
        sub_single_mem_divisible hx (i := i) (c := E x i) (by simp)
  have last (p v) : C p v ⊔ A n ∅ = C p v := sup_of_le_left fun x hx =>
    (memC ..).2 ⟨(memA ..).2 fun i => (pow_dvd_pow _ S.le).trans (hx.1 i), fun a => by
      simpa only [← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff] using divides p v a hx⟩
  have le (p v) : C p v ≤ A S.k ∅ := inf_le_left
  have h₁ := M.norm_sq_le_of_coneAdd (w := w) hb hX (fun _ _ => M.height_info _) add
  have h₂ := M.energy_le (w := w) hb hX S.le A (by simp [A, divisible_univ]) _ piece 0
  have h₃ := M.energy_le_of_le (w := w) hb hX le 0
  rw [energy] at h₂
  simp only [sup_of_le_right (le _ _), integral_const] at h₁
  simp only [last, sub_zero] at h₂
  rw [Digits.logCardTops]
  linarith

theorem noise_norm_barycentre_infoSubWhole_sq_le (hb : 0 < b) (hX : 0 < X)
    (dual : ∀ p v, IsDual (f p v) (F p v)) (injective : ∀ p v, Function.Injective (pos p v))
    (e : ι → V) (free : ∀ z : ι → ZMod (ℓ ^ n), ∑ i, z i • e i = 0 → ∀ i, z i ∈ S.primePowerIdeal₂)
    (near : ∀ p v a, ∃ μ : ι → ZMod (ℓ ^ n),
      F p v a = e (pos p v a) + (ℓ : ZMod (ℓ ^ n)) • ∑ i, μ i • e i) :
    ‖M.barycentre (fun p v => M.noise (S.kept (f p v) (F p v))) w b X‖ ^ 2 ≤
      (∑ i, (M.integral (window w X) fun p v => if ∃ a, pos p v a = i then 1 else 0) ^ 2) *
        (S.k * log ℓ) := by
  let E := Fintype.linearCombination (ZMod (ℓ ^ n)) e
  let A (j : ℕ) (s : Finset ι) := (divisible ℓ n j s).map E.toAddMonoidHom
  let C (p) (v : M.Place p) :=
    A S.k ∅ ⊔ (Fintype.linearCombination (ZMod (ℓ ^ n)) (F p v)).toAddMonoidHom.range
  have memA (j s x) : x ∈ A j s ↔ ∃ z ∈ divisible ℓ n j s, E z = x := .rfl
  have memC (p v x) : x ∈ C p v ↔ ∃ y ∈ A S.k ∅, ∃ c : σ → ZMod (ℓ ^ n), y + ∑ a, c a • F p v a = x := by
    simp [C, AddSubgroup.mem_sup, Fintype.linearCombination_apply]
  choose μ hμ using near
  have hF (p v a) : F p v a = E (Pi.single (pos p v a) 1 + (ℓ : ZMod (ℓ ^ n)) • μ p v a) := by
    rw [map_add, map_smul, Fintype.linearCombination_apply_single, one_smul]
    exact hμ p v a
  have divides (p v a) {j s x} (h : x ∈ A j s) : (ℓ : ZMod (ℓ ^ n)) ^ j ∣ f p v a x := by
    obtain ⟨z, hz, rfl⟩ := (memA ..).1 h
    simpa [E, Fintype.linearCombination_apply] using
      dvd_sum (s := univ) fun i _ => (hz.1 i).mul_right (f p v a (e i))
  have along (p v) {j} {c : σ → ZMod (ℓ ^ n)} (h : ∀ a, (ℓ : ZMod (ℓ ^ n)) ^ j ∣ c a) :
      ∑ a, c a • F p v a ∈ A j ∅ := sum_mem fun a _ => by
    rw [hF, ← map_smul]
    exact ⟨_, mem_divisible_empty.2 fun _ => (h a).mul_right _, rfl⟩
  have le (p v) : A S.k ∅ ≤ C p v := le_sup_left
  have add (p v) : M.noise (S.kept (f p v) (F p v)) ∔ M.infoMod (A S.k ∅) = M.infoMod (C p v) := by
    have frame := S.isFrame_kept (dual p v)
    have inj : Function.Injective fun x => (S.kept (f p v) (F p v) x, (x : V ⧸ A S.k ∅)) :=
      fun x y h => frame.eq x y (congrArg Prod.fst h) <| funext fun a => S.low_eq_low.2 <| by
        simpa [S.mem_primePowerIdeal_iff_pow_dvd] using divides p v a (QuotientAddGroup.eq_iff_sub_mem.1 (congrArg Prod.snd h))
    have factors : Function.FactorsThrough (QuotientAddGroup.mk : V → V ⧸ C p v)
        (S.kept (f p v) (F p v)) := fun x y h => by
      have keep (x : V) : (x : V ⧸ C p v) = S.kept (f p v) (F p v) x :=
        QuotientAddGroup.eq_iff_sub_mem.2 ((memC ..).2
          ⟨0, zero_mem _, fun a => S.low (f p v a x), by simp [Digits.kept]⟩)
      rw [keep x, h, ← keep]
    rw [Points.noise, coneAdd_comm, ← Points.coneAdd_neg_assoc, coneAdd_comm (M.infoMod _),
      Points.infoMod, (M.info_coneAdd_info (isUniform_mk _) (isUniform_mk (C p v))
        (isUniform_of_injective inj) factors (mk_factorsThrough (le p v)) fun x y h => ?_).1,
      M.info_of_injective inj, coneAdd_comm (M.whole V), Points.coneAdd_whole_neg, Points.infoMod]
    obtain ⟨z, kept, low⟩ := frame.exists_pair x y
    obtain ⟨u, hu, c, hc⟩ := (memC ..).1 (QuotientAddGroup.eq_iff_sub_mem.1 ((factors kept).trans h))
    refine ⟨z, kept, QuotientAddGroup.eq_iff_sub_mem.2 (hc ▸ add_mem hu (along p v fun a => ?_))⟩
    have := S.mem_primePowerIdeal_iff_pow_dvd.1 (S.low_eq_low.1 (congrFun low a))
    rwa [← map_sub, ← hc, map_add, (dual p v).apply_sum, dvd_add_right (divides p v a hu)] at this
  have piece (j) (_ : 0 ≤ j) (hj : j < S.k) (s i) (_ : i ∉ s) :
      M.IsPiece ℓ C (fun p v => ¬∃ a, pos p v a = i) (A j (insert i s)) (A j s) := by
    refine ⟨AddSubgroup.map_mono fun x hx => (mem_divisible_insert.1 hx).1,
      ⟨E (Pi.single i ((ℓ : ZMod (ℓ ^ n)) ^ j)), fun x hx => ?_⟩, fun p v other x hx mem => ?_,
      fun p v used x hx => ?_⟩ <;> obtain ⟨z, hz, rfl⟩ := (memA ..).1 hx
    · obtain ⟨m, lt, mem⟩ := exists_figure hz i
      exact ⟨m, lt, (memA ..).2 ⟨_, mem, by rw [map_sub, map_nsmul]⟩⟩
    · obtain ⟨u, hu, c, hc⟩ := (memC ..).1 mem
      have coefficient (a) : (ℓ : ZMod (ℓ ^ n)) ^ j ∣ c a := by
        have := divides p v a hx
        rwa [← hc, map_add, (dual p v).apply_sum,
          dvd_add_right ((pow_dvd_pow _ hj.le).trans (divides p v a hu))] at this
      obtain ⟨t, ht, rfl⟩ := (memA ..).1 hu
      simp only [hF, ← map_smul, ← map_sum, ← map_add] at hc
      rw [← sub_eq_zero, ← map_sub] at hc
      refine ⟨z, mem_divisible_insert.2 ⟨hz, (dvd_sub_right ?_).1
        ((pow_dvd_pow _ hj).trans (S.mem_primePowerIdeal_iff_pow_dvd.1 (free _ hc i)))⟩, rfl⟩
      rw [Pi.add_apply, Finset.sum_apply]
      refine ((pow_dvd_pow _ hj).trans (ht.1 i)).add (dvd_sum fun a _ => ?_)
      simpa [not_exists.1 other a, pow_succ] using
        mul_dvd_mul (coefficient a) (dvd_mul_right (ℓ : ZMod (ℓ ^ n)) (μ p v a i))
    · classical
      obtain ⟨a, rfl⟩ := not_not.1 used
      refine ⟨z (pos p v a) • F p v a,
        (memC ..).2 ⟨0, zero_mem _, Pi.single a (z (pos p v a)), by simp [Pi.single_apply]⟩, ?_⟩
      rw [hF, ← map_smul, ← map_sub, smul_add, ← sub_sub, ← Pi.single_smul]
      refine ⟨_, sub_mem (sub_single_mem_divisible hz (by simp)) (mem_divisible_of_dvd fun k => ?_), rfl⟩
      rw [pow_succ]
      exact mul_dvd_mul (hz.1 _) (dvd_mul_right ..)
  have first (p v) : C p v ≤ A 0 ∅ := fun x hx => by
    obtain ⟨_, ⟨t, -, rfl⟩, c, rfl⟩ := (memC ..).1 hx
    exact add_mem ⟨t, mem_divisible_empty.2 (by simp), rfl⟩ (along p v (by simp))
  have share (i) : ((M.integral (window w X) fun p v => if ¬∃ a, pos p v a = i then 1 else 0) -
      weight (window w X)) ^ 2 =
      (M.integral (window w X) fun p v => if ∃ a, pos p v a = i then 1 else 0) ^ 2 := by
    rw [← neg_sq, neg_sub, ← mul_one (weight _), ← M.integral_const, ← integral_sub]
    congr! 4
    split_ifs <;> simp
  have h₁ := M.norm_sq_le_of_coneAdd (w := w) hb hX (fun _ _ => M.noise_heightLE_infoSubWhole _) add
  have h₂ := M.energy_le (w := w) hb hX S.k.zero_le A (by simp [A, divisible_univ]) _ piece
    (weight (window w X))
  have h₃ := M.energy_le_of_le (w := w) hb hX first (weight (window w X))
  rw [energy] at h₂
  simp only [sup_of_le_left (le _ _), share, Nat.cast_zero] at h₁ h₂
  linarith

end FontaineMazurTheory.Traces.Model
