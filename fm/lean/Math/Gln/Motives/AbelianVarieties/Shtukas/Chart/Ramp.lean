import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags QuotientAddGroup

def Spaces.quotientFlagSum (S : Spaces) {X : Type} [AddCommGroup X] (D : ℕ → AddSubgroup X) : ℕ → S.Flag X
  | 0 => 0
  | m + 1 => (S.quotientFlagSum D m + S.quot (D m))

namespace System
variable (S : System) {X : Type} [AddCommGroup X]

def OnChain (A : Set (AddSubgroup X)) (y : S.Flag X) : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ι → Setoid X), IsChart q → (∀ D ∈ A, S.quot D ∈ Set.range (S.chart q)) →
    y ∈ Set.range (S.chart q)

variable {A : Set (AddSubgroup X)} {y z : S.Flag X} {D : ℕ → AddSubgroup X} {m : ℕ} {B B' : AddSubgroup X}

namespace OnChain
variable {S}

theorem quot (h : B ∈ A) : S.OnChain A (S.quot B) := fun _ _ _ _ k => k B h

variable [Finite X]

theorem zero : S.OnChain A 0 := fun _ _ _ h _ => (S.coneFlat_chart h).zero_mem

theorem whole (b : ℝ) : S.OnChain A (S.whole X b) := fun _ _ _ h _ => ⟨_, (S.whole_eq_chart h b).symm⟩

theorem add (a : S.OnChain A y) (b : S.OnChain A z) : S.OnChain A (y + z) :=
  fun ι _ q h k => (S.coneFlat_chart h).add_mem_cone₂ (a ι q h k) (b ι q h k)

theorem smul (a : S.OnChain A y) (t : ℝ) : S.OnChain A ((t : ℝ) • y) :=
  fun ι _ q h k => (S.coneFlat_chart h).dil_mem (a ι q h k) t

theorem onChain_quotientFlagSum (h : ∀ i < m, D i ∈ A) : S.OnChain A (S.quotientFlagSum D m) := by
  induction m with
  | zero => exact zero
  | succ m ih => exact (ih fun i l => h i (by omega)).add (quot (h m (by omega)))

end OnChain

variable [Finite X]

theorem size_quot_le (B : AddSubgroup X) : ‖S.quot B‖ ≤ √(Real.log (Nat.card X)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [size_quot_sq]
  exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero B.index_ne_zero_of_finite))
    (Nat.cast_le.2 (Nat.le_of_dvd Nat.card_pos B.index_dvd_card))

theorem norm_ramp_le (D : ℕ → AddSubgroup X) (m : ℕ) : ‖S.quotientFlagSum D m‖ ≤ m * √(Real.log (Nat.card X)) := by
  induction m with
  | zero => simp [Spaces.quotientFlagSum]
  | succ m ih =>
    push_cast
    rw [Spaces.quotientFlagSum]
    linarith [GaussianFoundations.Flag.norm_add_le (S.quotientFlagSum D m) (S.quot (D m)), S.size_quot_le (D m)]

theorem ramp_add_quot (anti : Antitone D) (B : AddSubgroup X) (m : ℕ) : (S.quotientFlagSum D (m + 1) + S.quot B) =
    (S.quotientFlagSum (fun i => Nat.casesOn i (D 0 ⊔ B) fun i => D (i + 1) ⊔ D i ⊓ B) (m + 1) + S.quot (D m ⊓ B)) := by
  obtain ⟨ι, _, q, h, k⟩ := exists_chart_of_chains anti.isChain_range (Set.subsingleton_singleton (a := B)).isChain
  let P (C : AddSubgroup X) := ∃ s, leftRel C = joint q s
  have mem {C} : P C → S.quot C ∈ Set.range (S.chart q) := fun ⟨s, e⟩ => ⟨_, by rw [Spaces.quot, e, S.read_joint h]⟩
  have pD (i) : P (D i) := k _ (.inl ⟨i, rfl⟩)
  have pB : P B := k _ (.inr rfl)
  have inf {C C'} : P C → P C' → P (C ⊓ C') := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, leftRel_inf a b⟩
  have sup {C C'} : P C → P C' → P (C ⊔ C') := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, h.leftRel_sup a b⟩
  have rp {E : ℕ → AddSubgroup X} (e : ∀ i, P (E i)) (m) : S.quotientFlagSum E m ∈ Set.range (S.chart q) :=
    OnChain.onChain_quotientFlagSum (A := {C | P C}) (fun i _ => e i) ι q h fun _ => mem
  have flat := S.coneFlat_chart h
  set E : ℕ → AddSubgroup X := fun i => Nat.casesOn i (D 0 ⊔ B) fun i => D (i + 1) ⊔ D i ⊓ B
  have pE : ∀ i, P (E i) := fun | 0 => sup (pD 0) pB | i + 1 => sup (pD _) (inf (pD i) pB)
  induction m with
  | zero =>
    simp only [Spaces.quotientFlagSum, FiniteCoverTheory.Flags.flag_zero_add]
    rw [quot_add_quot₂, FiniteCoverTheory.Flags.coneAdd_comm₂]; rfl
  | succ m ih =>
    rw [Spaces.quotientFlagSum, ← AbelianMotives.Flags.add_right_comm_of_rotates (flat.rotates (rp pD _) (mem (pD _)) (mem pB)), ih,
      (flat.rotates (rp pE _) (mem (inf (pD _) pB)) (mem (pD _))).assoc, quot_add_quot₂, add_comm (S.quot _),
      inf_comm _ (D (m + 1)), ← inf_assoc, inf_of_le_left (anti m.le_succ), sup_comm]
    exact (flat.rotates (rp pE _) (mem (pE (m + 1))) (mem (inf (pD _) pB))).assoc.symm

theorem ramp_add_quot_congr (anti : Antitone D) (top : D 0 ⊔ B = D 0 ⊔ B') (bot : D m ⊓ B = D m ⊓ B')
    (mid : ∀ i < m, D (i + 1) ⊔ D i ⊓ B = D (i + 1) ⊔ D i ⊓ B') :
    (S.quotientFlagSum D (m + 1) + S.quot B) = (S.quotientFlagSum D (m + 1) + S.quot B') := by
  have congr {E E' : ℕ → AddSubgroup X} (m) (h : ∀ i < m, E i = E' i) : S.quotientFlagSum E m = S.quotientFlagSum E' m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Spaces.quotientFlagSum, Spaces.quotientFlagSum, ih fun i l => h i (by omega), h m (by omega)]
  rw [S.ramp_add_quot anti, S.ramp_add_quot anti, bot, congr]
  rintro (_ | i) l
  exacts [top, mid i (by omega)]

theorem add_ramp_add_quot_congr (chain : IsChain (· ≤ ·) A) (hy : S.OnChain A y) (hD : ∀ i ≤ m, D i ∈ A) (anti : Antitone D)
    (top : D 0 ⊔ B = D 0 ⊔ B') (bot : D m ⊓ B = D m ⊓ B') (mid : ∀ i < m, D (i + 1) ⊔ D i ⊓ B = D (i + 1) ⊔ D i ⊓ B') :
    ((y + S.quotientFlagSum D (m + 1)) + S.quot B) = ((y + S.quotientFlagSum D (m + 1)) + S.quot B') := by
  have assoc (B : AddSubgroup X) : Rotates y (S.quotientFlagSum D (m + 1)) (S.quot B) := by
    obtain ⟨ι, _, q, h, -, k⟩ := S.exists_chart_quot chain (Set.subsingleton_singleton (a := B)).isChain
    exact (S.coneFlat_chart h).rotates (hy ι q h fun D m => k D (.inl m))
      (OnChain.onChain_quotientFlagSum (fun i l => hD i (by omega)) ι q h fun D m => k D (.inl m)) (k B (.inr rfl))
  rw [(assoc B).assoc, (assoc B').assoc, S.ramp_add_quot_congr anti top bot mid]

variable {S} in
theorem Hom.flag_add_of_mem_range_chart {T : System} (f : S.Hom T) {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Fintype ι] {q : ι → Setoid Ω}
    (h : IsChart q) {y z : S.Flag Ω} : y ∈ Set.range (S.chart q) → z ∈ Set.range (S.chart q) →
    f.flag (y + z) = (f.flag y + f.flag z) := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [chart_add_chart₂ _ h, f.flag_chart h]

variable {S} in
theorem Hom.flag_ramp_of_antitone {T : System} (f : S.Hom T) (anti : Antitone D) (m : ℕ) : f.flag (S.quotientFlagSum D m) = T.quotientFlagSum D m := by
  obtain ⟨ι, _, q, h, -, k⟩ := S.exists_chart_quot anti.isChain_range anti.isChain_range
  rw [Set.union_self] at k
  induction m with
  | zero => exact f.flag_zero
  | succ m ih =>
    rw [Spaces.quotientFlagSum, f.flag_add_of_mem_range_chart h (OnChain.onChain_quotientFlagSum (fun i _ => Set.mem_range_self i) ι q h k) (k _ ⟨m, rfl⟩), ih,
      f.flag_quot, Spaces.quotientFlagSum]

end System
end ShtukaTheory
