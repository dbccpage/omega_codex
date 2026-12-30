import Gln.GaussianModel.Foundations.Ultralimits.Diagonal
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.RankTwo.Arithmetic.Defs
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.Defs
import Gln.GaussianModel.RankTwo.Square.ModerateSize.SizeBounds

noncomputable section
namespace RankTwoForms.Arithmetic.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Square Filter Topology Real

variable (Λ : Legs) {L : Lin} [World L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {X : ℕ → L.Sub ι} {e : ℕ → ℝ} {ε : ℝ}

instance unbounded_legs : Unbounded (Λ.𝒰 : Filter ℕ) := .of_tendsto Λ.tendsto

theorem tendsto_norms : Tendsto (fun n => (Λ.σ n).1) Λ.𝒰 atTop := tendsto_exp_comp_atTop.1 (tendsto_atTop_mono' _ (by simpa [EventuallyLE] using Λ.moderate 1) Λ.tendsto)

theorem tendsto_legs : Tendsto Λ.σ Λ.𝒰 remote := tendsto_remote.2 Λ.tendsto_norms

def NearFar (ε : ℝ) (n : ℕ) (X : L.Sub ι) : Prop := ∃ B : {B : L.Sub ι // Bdl B}, ht B.1 ≤ ε * (Λ.D n * exp (Λ.σ n).1) ∧ dist B.1 X ≤ ε

variable {Λ} {Y : (FieldUltrapower Λ.𝒰 L).Sub ι}

theorem exists_isFar (t : Tendsto e Λ.𝒰 (𝓝 0)) (h : ∀ᶠ n in Λ.𝒰, Λ.NearFar (e n) n (X n)) : ∃ B, Λ.IsFar B ∧ ulim Λ.𝒰 B = ulim Λ.𝒰 X := by
  obtain ⟨B, b⟩ := h.choice
  refine ⟨(B ·), ⟨fun n => (B n).2, fun ε p => ?_⟩, ultralimit_eq_iff.2 (squeeze_zero' (by simp) (b.mono fun _ h => h.2) t)⟩
  filter_upwards [b, t.eventually_le_const p, Λ.tendsto.eventually_ge_atTop 0] with n b l d
  grw [b.1, l]

theorem nearFar (m : ulim Λ.𝒰 X ∈ closure {Y | ∃ B, Λ.IsFar B ∧ ulim Λ.𝒰 B = Y}) (ε) (p : 0 < ε) : ∀ᶠ n in Λ.𝒰, Λ.NearFar ε n (X n) := by
  obtain ⟨_, ⟨B, b, rfl⟩, d⟩ := Metric.mem_closure_iff.1 m ε p
  filter_upwards [b.low ε p, (tendsto_dist_ultralimit Λ.𝒰 X B).eventually_le_const d] with n l d using ⟨⟨_, b.bdl n⟩, l, dist_comm (X n) _ ▸ d⟩

theorem IsFar.mem (b : Λ.IsFar X) : Λ.far L (ulim Λ.𝒰 X) := SubField.sInf_apply.2 fun _ h => h _ _ b

theorem IsFar.of_ht_le {Z : ℕ → L.Sub κ} (x : Λ.IsFar X) (b : ∀ n, Bdl (X n) → Bdl (Z n) ∧ ht (Z n) ≤ ht (X n)) : Λ.IsFar Z :=
  ⟨fun n => (b n (x.bdl n)).1, fun ε p => (x.low ε p).mono fun n => (b n (x.bdl n)).2.trans⟩

theorem isFar_of_bounded {c} (b : ∀ n, Bdl (X n) ∧ ht (X n) ≤ c) : Λ.IsFar X :=
  ⟨fun n => (b n).1, fun _ p =>
    (((Λ.tendsto.atTop_mul_atTop₀ (tendsto_exp_atTop.comp Λ.tendsto_norms)).const_mul_atTop p).eventually_ge_atTop c).mono fun n => (b n).2.trans⟩

theorem far_iff : Λ.far L Y ↔ ∃ B, Λ.IsFar B ∧ ulim Λ.𝒰 B = Y := by
  refine ⟨fun h => SubField.sInf_apply.1 h ⟨⟨fun Y => ∃ B, Λ.IsFar B ∧ ulim Λ.𝒰 B = Y, ?_, ?_, ?_, ?_⟩,
    fun _ _ => isClosed_of_closure_subset fun Y m => ?_, ?_⟩ fun _ _ B b => ⟨B, b, rfl⟩, fun ⟨_, b, e⟩ => e ▸ b.mem⟩
  · exact ⟨fun _ => ⊤, isFar_of_bounded fun _ => ⟨Class.top _, le_rfl⟩, ultralimit_top₂⟩
  · rintro _ _ _ _ ⟨B, b, rfl⟩ ⟨C, c, rfl⟩
    refine ⟨_, ⟨fun n => Bdl.inf (b.bdl n) (c.bdl n), fun ε p => ?_⟩, ultralimit_inf _ _⟩
    filter_upwards [b.low _ (half_pos p), c.low _ (half_pos p)] with n _ _
    linarith [ht_inf_le (b.bdl n) (c.bdl n)]
  · rintro _ _ _ _ f _ ⟨B, b, rfl⟩; exact ⟨fun n => (B n).map f, b.of_ht_le fun n h => ⟨Bdl.map h, ht_map_le f h⟩, by simp⟩
  · rintro _ _ _ _ f _ ⟨B, b, rfl⟩; exact ⟨fun n => (B n).comap f, b.of_ht_le fun n h => ⟨Bdl.comap h, ht_comap_le f h⟩, by simp⟩
  · obtain ⟨X, -, rfl⟩ := exists_ultralimit_eq Y
    obtain ⟨e, -, t, h⟩ := exists_slow_pos (nearFar m)
    exact exists_isFar t h
  · rintro _ _ g _ ⟨B, b, rfl⟩; exact ⟨fun n => perm g (B n), b.of_ht_le fun n h => ⟨(subbundle_perm_iff g).2 h, (ht_perm g h).le⟩, by simp⟩

theorem far_udiag (Z : L.Sub ι) : Λ.far L (udiag Λ.𝒰 L Z) :=
  closure_minimal (fun B b => by simpa using (isFar_of_bounded (Λ := Λ) (X := fun _ => B) fun _ => ⟨b, le_rfl⟩).mem)
    (((Λ.far L).preimage (udiag Λ.𝒰 L)).closed ι) (Degrees.dense Z)

theorem constants_le_far : (constants L).upow Λ.𝒰 ≤ Λ.far L := fun _ _ _ h => by
  obtain ⟨X, -, n, rfl⟩ := SubField.uprod_apply.1 h
  exact (isFar_of_bounded fun k => ⟨(n k).1, (n k).2.le⟩).mem

theorem ultrapower_constants_condition [HasCopies L] (Y : (FieldUltrapower Λ.𝒰 L).Sub ι) : old ((constants L).upow Λ.𝒰) Y :=
  have r := Integers.rich (le_refl (constants L))
  (r.upow Λ.𝒰).swaps_iff_le_exchangeable.1 (((r.swaps_iff_le_exchangeable (F := ⊤)).2 fun _ _ X _ => exchangeable_of_constants_le le_rfl X).upow Λ.𝒰) (by simp [SubField.upow])

theorem rich_of_constants_ultrapower_le [HasCopies L] {F} (l : (constants L).upow Λ.𝒰 ≤ F) : F.Rich :=
  ((Integers.rich le_rfl).upow Λ.𝒰).hasPackingsAndSwaps_of_le_of_le l fun _ _ Y _ => ultrapower_constants_condition Y

theorem rich_farField [HasCopies L] : (Λ.far L).Rich := rich_of_constants_ultrapower_le constants_le_far

instance isRich_farField_lin [HasCopies L] : IsRich (Λ.far L).lin := rich_farField.isRich_lin

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {P : SubField L} {A : ℕ → Posn → L.Sub ι}

variable (Λ Q P) in
def NearRational (ε : ℝ) (n : ℕ) (X : L.Sub ι) : Prop := ∃ B, Q.Sized P ε (exp (ε * (Λ.σ n).1)) B ∧ dist (B (posn (Λ.σ n))) X ≤ 2 * ε

theorem rational_ultralimit (a : Q.Rational P Λ.𝒰 (fun n => (Λ.σ n).1) A) : Λ.rational Q P (ulim Λ.𝒰 fun n => A n (posn (Λ.σ n))) := SubField.sInf_apply.2 fun _ h => h _ _ a

theorem nearRational (m : ulim Λ.𝒰 X ∈ closure {Y | ∃ A, Q.Rational P Λ.𝒰 (fun n => (Λ.σ n).1) A ∧ (ulim Λ.𝒰 fun n => A n (posn (Λ.σ n))) = Y}) (ε) (p : 0 < ε) :
    ∀ᶠ n in Λ.𝒰, Λ.NearRational Q P ε n (X n) := by
  obtain ⟨_, ⟨A, a, rfl⟩, d⟩ := Metric.mem_closure_iff.1 m ε p
  filter_upwards [a.near ε p, (tendsto_dist_ultralimit Λ.𝒰 X _).eventually_le_const d] with n ⟨B, b, l⟩ d
  exact ⟨B, b, by linarith [l (posn (Λ.σ n)) le_rfl, dist_triangle (X n) (A n (posn (Λ.σ n))) (B (posn (Λ.σ n))), dist_comm (X n) (B (posn (Λ.σ n)))]⟩

variable [Q.Taylor]

theorem exists_rational (t : Tendsto e Λ.𝒰 (𝓝 0)) (h : ∀ᶠ n in Λ.𝒰, Λ.NearRational Q P (e n) n (X n)) :
    ∃ A, Q.Rational P Λ.𝒰 (fun n => (Λ.σ n).1) A ∧ (ulim Λ.𝒰 fun n => A n (posn (Λ.σ n))) = ulim Λ.𝒰 X := by
  obtain ⟨B, b⟩ := h.choice
  refine ⟨B, ⟨Λ.tendsto_norms, b.mono fun _ h => h.1.isFn, fun ε p => ?_⟩,
    ultralimit_eq_iff.2 (squeeze_zero' (by simp) (b.mono fun _ h => h.2) (by simpa using t.const_mul 2))⟩
  filter_upwards [b, t.eventually_le_const p, Λ.tendsto_norms.eventually_ge_atTop 0] with n b l d
  exact ⟨B n, b.1.mono l (by gcongr), by simp [p.le]⟩

variable [Q.Rationals] (le : Θ.field ≤ P)
include le

theorem constants_le_rational : (constants L).upow Λ.𝒰 ≤ Λ.rational Q P := fun _ _ _ h => by
  obtain ⟨X, -, n, rfl⟩ := SubField.uprod_apply.1 h
  have m k : P (X k) := le (constants_le_fieldOf _ (n k))
  exact rational_ultralimit ((Rationals.out le Λ.tendsto_norms).const fun ε p => .of_forall fun k =>
    ⟨m k, X k, m k, (n k).1, by simp [p.le], (n k).2.le.trans (exp_pos _).le⟩)

theorem rational_iff : Λ.rational Q P Y ↔ ∃ A, Q.Rational P Λ.𝒰 (fun n => (Λ.σ n).1) A ∧ (ulim Λ.𝒰 fun n => A n (posn (Λ.σ n))) = Y := by
  have R := Rationals.out (Q := Q) le Λ.tendsto_norms
  refine ⟨fun h => SubField.sInf_apply.1 h ⟨⟨fun Y => ∃ A, Q.Rational P Λ.𝒰 (fun n => (Λ.σ n).1) A ∧ (ulim Λ.𝒰 fun n => A n (posn (Λ.σ n))) = Y, ?_, ?_, ?_, ?_⟩,
    fun _ _ => isClosed_of_closure_subset fun Y m => ?_, ?_⟩ fun _ _ B b => ⟨B, b, rfl⟩, fun ⟨_, b, e⟩ => e ▸ rational_ultralimit b⟩
  · exact ⟨fun _ _ => ⊤, R.const fun ε p => .of_forall fun k => ⟨P.top, ⊤, P.top, Class.top _, by simp [p.le], by simp [exp_nonneg]⟩, ultralimit_top₂⟩
  · rintro _ _ _ _ ⟨B, b, rfl⟩ ⟨C, c, rfl⟩; exact ⟨_, R.inf b c, by simp⟩
  · rintro _ _ _ _ f _ ⟨B, b, rfl⟩; exact ⟨_, R.map f b, by simp⟩
  · rintro _ _ _ _ f _ ⟨B, b, rfl⟩; exact ⟨_, R.comap f b, by simp⟩
  · obtain ⟨X, -, rfl⟩ := exists_ultralimit_eq Y
    obtain ⟨e, -, t, h⟩ := exists_slow_pos (nearRational m)
    exact exists_rational t h
  · rintro _ _ g _ ⟨B, b, rfl⟩; exact ⟨_, R.copy (fun _ => g) b, by simp⟩

theorem constants_le_base : (constants L).upow Λ.𝒰 ≤ Λ.base Q P := le_inf (constants_le_rational le) constants_le_far

theorem rich_rationalField [HasCopies L] : (Λ.rational Q P).Rich := rich_of_constants_ultrapower_le (constants_le_rational le)

theorem rich_baseField [HasCopies L] : (Λ.base Q P).Rich := rich_of_constants_ultrapower_le (constants_le_base le)

theorem exists_base {p : ℝ → ℕ → (α → L.Sub ι) → Prop}
    (h : ∀ ε > 0, ∃ X : α → ℕ → L.Sub ι, (∀ a, Λ.base Q P (ulim Λ.𝒰 (X a))) ∧ ∀ᶠ n in Λ.𝒰, p ε n (X · n)) :
    ∃ (e : ℕ → ℝ) (X : α → ℕ → L.Sub ι), Tendsto e Λ.𝒰 (𝓝 0) ∧ (∀ a, Λ.base Q P (ulim Λ.𝒰 (X a))) ∧ ∀ᶠ n in Λ.𝒰, p (e n) n (X · n) := by
  obtain ⟨e, -, t, k⟩ := exists_slow_pos (l := (Λ.𝒰 : Filter ℕ))
    (p := fun ε n => ∃ X, (∀ a, Λ.NearRational Q P ε n (X a) ∧ Λ.NearFar ε n (X a)) ∧ p ε n X) fun ε q => by
      obtain ⟨X, m, k⟩ := h ε q
      exact ((eventually_all.2 fun a => (nearRational (subset_closure ((rational_iff le).1 (m a).1)) ε q).and
        (nearFar (subset_closure (far_iff.1 (m a).2)) ε q)).and k).mono fun n h => ⟨_, h⟩
  obtain ⟨X, x⟩ := k.choice
  exact ⟨e, fun a n => X n a, t, fun a => ⟨(rational_iff le).2 (exists_rational t (x.mono fun _ h => (h.1 a).1)),
    far_iff.2 (exists_isFar t (x.mono fun _ h => (h.1 a).2))⟩, x.mono fun _ h => h.2⟩

end RankTwoForms.Arithmetic.Legs
