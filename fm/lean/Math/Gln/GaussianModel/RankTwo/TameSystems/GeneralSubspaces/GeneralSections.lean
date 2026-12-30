import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.PolynomialGrowth
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.DoublyGeneralSection

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N A G G' V B K : ∀ n, (Ω n).Sub Unit} {S R : I → Set Site}
open General

theorem Rational.exists_isSection (x : 𝓕.Rational fun n => sys (N n) (A n)) {ε : I → ℝ} (e : ∀ n, 0 < ε n) (c : ∀ n, (R n).Countable)
    (o : ∀ᶠ n in 𝓕.𝒰, (S n).Countable ∧ On (S n) (N n) ∧ On (S n) (A n)) (d : ∀ᶠ n in 𝓕.𝒰, Disjoint (R n) (S n)) : ∃ (G : _) (U : I → Set Site),
      𝓕.IsGeneral N A G ∧ ∀ᶠ n in 𝓕.𝒰, IsSection (𝓕.const n) (S n) (U n) (ε n) (N n) (A n) (G n) ∧ Disjoint (R n) (U n) := by
  obtain ⟨C, C0, le⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun i => eventually_ge_atTop (𝓕.deg (fun n => sys (N n) (A n)) i))).exists
  have pos (j : ℕ) : 0 < 1 / (j + 1 : ℝ) := by positivity
  choose t host small using fun j : ℕ => (((x.uncrowded le).eventually_hasRatioModuloSubsystem x.over le_rfl C0 (lt_add_of_pos_right 1 (pos j)) o).and
    ((tendsto_id.const_div_atTop (40 * C)).eventually_lt_const (pos j))).exists
  choose X r _ host using host
  obtain ⟨p, spec⟩ := exists_diagonal (l := (𝓕.𝒰 : Filter I)) (C := ℕ) (A := fun n => (Ω n).Sub Unit × Set Site)
    (p := fun j n p => (IsSection (𝓕.const n) (S n) p.2 (ε n) (N n) (A n) p.1 ∧ Disjoint (R n) p.2) ∧
      Fills (𝓕.const n) (2 * (1 / (j + 1))) (X j n) (N n) (A n) p.1) fun s => by
    filter_upwards [x.over, o, d, (eventually_all_finset s).2 fun j _ => host j] with n x ⟨cS, oN, oA⟩ d host
    rw [Sys.over_sys] at x
    obtain ⟨G, U, g, f⟩ := General.exists_isSection (α := s) (θ' := fun j => 2 * (1 / (j.1 + 1))) (𝓕.term n).rich cS x.1 oN oA
      ((𝓕.term n).rich.swaps_iff_le_exchangeable.1 (𝓕.term n).swaps x.2.1) x.2.2 (e n) (fun j => (pos j).le) (fun j => by have := small j; rw [id] at this; linarith)
      fun j => host j j.2
    obtain ⟨σ, fix, far⟩ := exists_perm_disjoint cS g.countable (c n) d
    refine ⟨(perm σ G, σ '' U), fun j m => ⟨⟨?_, far⟩, ?_⟩⟩
    · simpa only [On.fixed oN fix, On.fixed oA fix, Set.EqOn.image_eq_self fix] using g.copy σ
    · simpa only [On.fixed oN fix, On.fixed oA fix] using (f ⟨j, m⟩).copy σ
  refine ⟨fun n => (p n).1, fun n => (p n).2, ⟨(spec 0).mono fun _ h => h.1.1.const, (spec 0).mono fun _ h => h.1.1.le, fun θ p => ?_⟩,
    (spec 0).mono fun _ h => h.1⟩
  obtain ⟨j, lt⟩ := exists_nat_one_div_lt (half_pos p)
  exact ⟨X j, r j, (spec j).mono fun _ h => h.2.mono (by linarith)⟩

theorem Rational.exists_section (x : 𝓕.Rational fun n => sys (N n) (A n)) (c : ∀ n, (R n).Countable)
    (o : ∀ᶠ n in 𝓕.𝒰, On (R n)ᶜ (N n) ∧ On (R n)ᶜ (A n)) : ∃ G, 𝓕.IsGeneral N A G ∧
      ∀ᶠ n in 𝓕.𝒰, On (R n)ᶜ (G n) ∧ rk (G n) = exc (N n) (A n) ∧ exc (G n) (A n) = exc (N n) (A n) := by
  choose S s a b using fun n => Sys.exists_sites (N n) (A n)
  obtain ⟨G, U, g, h⟩ := x.exists_isSection (S := fun n => S n \ R n) (fun _ => one_pos) c
    (o.mono fun n o => ⟨(s n).mono Set.sdiff_subset, On.inter (a n) o.1, On.inter (b n) o.2⟩) (.of_forall fun _ => Set.disjoint_sdiff_right)
  exact ⟨G, g, h.mono fun _ h => ⟨On.compl h.1.on h.2, h.1.rk_eq, h.1.exc_eq⟩⟩

theorem IsGeneral.cls_eq (g : 𝓕.IsGeneral N A G) (x : 𝓕.Rational fun n => sys (N n) (A n)) (v : 𝓕.Rational fun n => sys (V n) (B n))
    (k : 𝓕.IsSubsystem V B K 1) (o : ∀ᶠ n in 𝓕.𝒰, ∃ S, (On S (N n) ∧ On S (A n) ∧ On S (G n)) ∧ On Sᶜ (V n) ∧ On Sᶜ (B n) ∧ On Sᶜ (K n)) :
    𝓕.cls (fun n => sys (N n ⊓ K n ⊔ G n ⊓ V n) (A n ⊔ B n)) = 𝓕.cls (fun n => sys (N n) (A n)) + 𝓕.cls fun n => sys (V n) (B n) := by
  have mul {X Y Z : ∀ n, Sys (Ω n)} (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (e : ∀ᶠ n in 𝓕.𝒰, X n * Y n = Z n) :
      𝓕.Rational Z ∧ 𝓕.cls Z = 𝓕.cls X + 𝓕.cls Y := ⟨(x.mul y).congr e, (cls_congr e).symm.trans (cls_mul x y)⟩
  obtain ⟨xv, whole⟩ := mul x v (Z := fun n => sys (N n ⊓ V n) (A n ⊔ B n)) (o.mono fun _ ⟨_, a, b⟩ => sys_mul a.1 a.2.1 b.1 b.2.1)
  have ideal : 𝓕.IsSubsystem (N ⊓ V) (A ⊔ B) (N ⊓ K ⊔ G ⊓ V) 1 := by
    have := x.over.isSubsystem.mul k (o.mono fun _ ⟨S, a, b⟩ => ⟨S, ⟨a.1, a.2.1, a.1⟩, b⟩)
    rw [mul_one] at this
    exact this.sup ((g.ideal x.over).mul v.over.isSubsystem (o.mono fun _ ⟨S, a, b⟩ => ⟨S, a, b.1, b.2.1, b.1⟩))
  refine le_antisymm (whole ▸ (ideal.incl xv.over).cls_le (ideal.rational xv one_pos).over xv)
    (le_of_forall_le_add (𝓕.cls fun n => sys (V n) (B n)) fun θ θ0 => ?_)
  obtain ⟨X, r, f⟩ := g.fills θ θ0
  obtain ⟨P, C, Z, spec⟩ : ∃ P C Z : ∀ n, (Ω n).Sub Unit, ∀ᶠ n in 𝓕.𝒰, (∃ S R, Disjoint S R ∧ On S (N n) ∧ On S (A n) ∧ On S (G n) ∧ On R (V n) ∧ On R (B n) ∧
      On R (K n) ∧ On (S ∪ R)ᶜ (P n) ∧ On (S ∪ R)ᶜ (C n) ∧ On Rᶜ (Z n)) ∧ sys (P n) (C n) = X n ∧ 𝓕.const n (Z n) ∧ G n ⊓ P n ⊔ Z n = N n ⊓ P n ∧
        exc (Z n) (A n ⊔ C n) ≤ θ * (exc (N n) (A n) * exc (P n) (C n)) := by
    have : ∀ᶠ n in 𝓕.𝒰, ∃ P C Z, (∃ S R, Disjoint S R ∧ On S (N n) ∧ On S (A n) ∧ On S (G n) ∧ On R (V n) ∧ On R (B n) ∧ On R (K n) ∧
        On (S ∪ R)ᶜ P ∧ On (S ∪ R)ᶜ C ∧ On Rᶜ Z) ∧ sys P C = X n ∧ 𝓕.const n Z ∧ G n ⊓ P ⊔ Z = N n ⊓ P ∧
          exc Z (A n ⊔ C) ≤ θ * (exc (N n) (A n) * exc P C) := by
      filter_upwards [o, f, r.over, x.over, g.le] with n ⟨S, ⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ f r x l
      obtain ⟨T, t, o⟩ := exists_on_family ![N n, A n, G n, V n, B n, K n]
      have d : Disjoint (T ∩ S) (T ∩ Sᶜ) := disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
      obtain ⟨P, C, Z, p, c, z, rest⟩ := f.exists_off r.source (Sys.over_sys.1 x).1 l (t.mono Set.inter_subset_left) (t.mono Set.inter_subset_left) d
        (On.inter (o 0) a₁) (On.inter (o 1) a₂) (On.inter (o 2) a₃)
      exact ⟨P, C, Z, ⟨_, _, d, On.inter (o 0) a₁, On.inter (o 1) a₂, On.inter (o 2) a₃, On.inter (o 3) b₁, On.inter (o 4) b₂, On.inter (o 5) b₃, p, c, z⟩, rest⟩
    simpa only [skolem] using this
  clear o f
  obtain ⟨o, spec⟩ := eventually_and.1 spec
  replace r := r.congr (spec.mono fun _ h => h.1.symm)
  obtain ⟨σ, z⟩ := exists_isSubsystem (𝓕 := 𝓕) (N := N ⊓ P) (K := Z) (spec.mono fun _ h => h.2.1) (spec.mono fun _ h => le_sup_right.trans h.2.2.1.le) (A ⊔ C)
  have small : σ ≤ θ := le_of_tendsto z.share (by
    filter_upwards [o, spec] with n ⟨S, R, _, _, _, _, _, _, _, _, _, _⟩ h
    exact div_le_of_le_mul₀ (exc_nonneg ..) θ0.le (h.2.2.2.trans_eq (congrArg _ (excess_inf_sup_of_on_compl₂ (S := S) ‹_› ‹_› (by sites) (by sites)).symm)))
  obtain ⟨xp, -⟩ := mul x r (Z := fun n => sys (N n ⊓ P n) (A n ⊔ C n))
    (o.mono fun _ ⟨S, R, _, _, _, _, _, _, _, _, _, _⟩ => sys_mul (S := S) ‹_› ‹_› (by sites) (by sites))
  have hosts {E} (e : 𝓕.IsSubsystem (N ⊓ V) (A ⊔ B) E 1) (on : ∀ n T, On T (N n) → On T (G n) → On T (V n) → On T (K n) → On T (E n)) :
      𝓕.IsSubsystem (N ⊓ V ⊓ P) (A ⊔ B ⊔ C) (E ⊓ P) 1 ∧ 𝓕.Rational (fun n => sys (E n ⊓ P n) (A n ⊔ B n ⊔ C n)) ∧
        𝓕.cls (fun n => sys (E n ⊓ P n) (A n ⊔ B n ⊔ C n)) = 𝓕.cls (fun n => sys (E n) (A n ⊔ B n)) + 𝓕.cls fun n => sys (P n) (C n) := by
    have s : ∀ᶠ n in 𝓕.𝒰, ∃ S, (On S (N n ⊓ V n) ∧ On S (A n ⊔ B n) ∧ On S (E n)) ∧ On Sᶜ (P n) ∧ On Sᶜ (C n) ∧ On Sᶜ (P n) :=
      o.mono fun n ⟨S, R, _, a₁, a₂, a₃, b₁, b₂, b₃, p, c, _⟩ => ⟨S ∪ R, ⟨Class.inf _ (On.inl a₁) (On.inr b₁), Class.sup _ (On.inl a₂) (On.inr b₂),
        on n _ (On.inl a₁) (On.inl a₃) (On.inr b₁) (On.inr b₃)⟩, p, c, p⟩
    exact ⟨by simpa using e.mul r.over.isSubsystem s, mul (e.rational xv one_pos) r (s.mono fun _ ⟨_, a, b⟩ => sys_mul a.2.2 a.2.1 b.1 b.2.1)⟩
  have rest {E} (e : 𝓕.IsSubsystem V B E 1) (on : ∀ n T, On T (V n) → On T (K n) → On T (E n)) : 𝓕.IsSubsystem (N ⊓ V ⊓ P) (A ⊔ B ⊔ C) (E ⊓ Z) σ ∧
      σ • 𝓕.cls (fun n => sys (E n ⊓ Z n) (A n ⊔ B n ⊔ C n)) = σ • (𝓕.cls (fun n => sys (E n) (B n)) + 𝓕.cls fun n => sys (Z n) (A n ⊔ C n)) := by
    have s : ∀ᶠ n in 𝓕.𝒰, ∃ S, (On S (V n) ∧ On S (B n) ∧ On S (E n)) ∧ On Sᶜ (N n ⊓ P n) ∧ On Sᶜ (A n ⊔ C n) ∧ On Sᶜ (Z n) :=
      o.mono fun n ⟨S, R, _, _, _, _, b₁, b₂, b₃, _, _, z⟩ => ⟨R, ⟨b₁, b₂, on n R b₁ b₃⟩, by clear on hosts; sites, by clear on hosts; sites, z⟩
    refine ⟨by convert e.mul z s using 1 <;> ac_rfl, ?_⟩
    obtain rfl | p := z.nonneg.eq_or_lt
    · simp
    exact congrArg _ (mul (e.rational v one_pos) (z.rational xp p)
      (s.mono fun _ ⟨_, a, b⟩ => (sys_mul a.2.2 a.2.1 b.2.2 b.2.1).trans (by rw [sup_left_comm, ← sup_assoc]))).2
  obtain ⟨-, all, e₁⟩ := hosts (E := N ⊓ V) xv.over.isSubsystem fun _ _ a _ b _ => Class.inf _ a b
  obtain ⟨i, -, e₂⟩ := hosts ideal fun _ _ a b c d => Class.sup _ (Class.inf _ a d) (Class.inf _ b c)
  obtain ⟨j, e₃⟩ := rest v.over.isSubsystem fun _ _ a _ => a
  obtain ⟨j', e₄⟩ := rest k fun _ _ _ a => a
  clear hosts rest
  have key := Rational.cls_sup_le (N := N ⊓ V ⊓ P) (A := A ⊔ B ⊔ C) all i j j' (by
    filter_upwards [spec, k.le] with n h l
    have := le_sup_right.trans h.2.2.1.le
    exact le_inf (le_inf (le_sup_of_le_left (le_inf (inf_le_right.trans (this.trans inf_le_left)) inf_le_left))
      (inf_le_right.trans (this.trans inf_le_right))) (inf_le_inf_right _ l))
  simp only [Pi.inf_apply, Pi.sup_apply] at key e₁ e₂
  rw [e₂, e₃, e₄, cls_congr (Y := fun n => sys (N n ⊓ V n ⊓ P n) (A n ⊔ B n ⊔ C n)), e₁, whole] at key
  · refine sub_nonneg.1 ((add_nonneg (add_nonneg (sub_nonneg.2 key) (smul_nonneg z.nonneg (Nef.cls fun n => sys (K n) (B n)).nonneg))
      (smul_nonneg (sub_nonneg.2 small) (Nef.cls fun n => sys (V n) (B n)).nonneg)).trans_eq (by module))
  filter_upwards [o, spec, i.le, j.le] with n ⟨S, R, d, _, _, oG, oV, _, _, oP, _, oZ⟩ h i j
  refine congrArg (sys · _) (le_antisymm (sup_le i j) ?_)
  rw [inf_comm (N n), inf_assoc, ← h.2.2.1, Indep.inf_sup ⟨R, oV, Class.inf _ (On.compl oG d.symm) (On.mono oP (by simp))⟩ ⟨R, oV, oZ⟩,
    ← inf_assoc, inf_comm (V n) (G n)]
  gcongr
  exact le_sup_right

end
end Maass.Varieties
