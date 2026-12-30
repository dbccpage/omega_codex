import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.SubmoduleFamily
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.ImposingMember

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails Filter Topology Submod

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {T : MovingFatPoint₂ O B u} {X : ℕ → Sys (Fun K.k)} {ε : ℝ} {R : ℕ → Set Site} {M N : Submod O B u}
  {s t : Multiset Member} {m : Member}

theorem exists_basis {X : Sys (Fun K.k)} (x : X.Over K.S.V.const K.S.V.field) {S : Set Site} (c : S.Countable) :
    ∃ d : Factor K.S.V.const K.S.V.field, Disjoint S (d.T ∪ d.c.new) ∧ Basis K.S.V.const d.g d.N d.A ∧ sys d.N d.A = X := by
  obtain ⟨N, A, T, -, _, _, _, rfl⟩ := X.exists_off c
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  obtain ⟨g, m, l, o, z, r⟩ := Jets.exists_section n a c (by sites) (by sites)
  obtain ⟨d, h, rfl, rfl, rfl⟩ := exists_factor K.S.V.rich x m l (r ▸ p) c (by sites) (by sites) o
  exact ⟨d, h, ⟨⟨m, l, by simp [excess_eq_rank_sub_rank_inf₂, z]⟩, r⟩, rfl⟩

def own (T : MovingFatPoint₂ O B u) (n : ℕ) : Sys (Fun K.k) := sys (T.pt n).part (T.probe n).kernel

theorem associatedObject_eq (T : MovingFatPoint₂ O B u) : own T = T.frame.sys * O.power B.members u := funext T.eq
theorem line_scaled_fatPoint (T : MovingFatPoint₂ O B u) : (K.scaled u).Line (own T) := associatedObject_eq T ▸ T.frame.line.mul (O.line_power T.top _)
theorem on_kernel (T : MovingFatPoint₂ O B u) (n) : On (T.pt n).sites (T.probe n).kernel := (T.probe n).on_kernel

theorem eventually_value_vanishes_of_serves (x : Plain u X) (s : T.Serves X) (e : 0 < ε) : ∀ᶠ y in terms O B u, letI p := T.pt y.2; letI q := y.1.pt y.2
    ∀ ⦃N A⦄, sys N A = X y.2 → On (p.sites ∪ q.sites)ᶜ N → On (p.sites ∪ q.sites)ᶜ A →
      exc (p.value N A ⊓ q.part) (q.value (p.part ⊓ N) ((T.probe y.2).kernel ⊔ A)) ≤ ε * (q.mass * (exc p.part (T.probe y.2).kernel * exc N A)) := by
  replace e := exists_split e 4; obtain ⟨ε, rfl, e⟩ := e
  refine eventually_curry_iff.2 ?_
  filter_upwards [((Plain.line (line_scaled_fatPoint T)).mul x).serves, fatPointFilter_off fun n => (T.pt n).countable] with T' s' off
  filter_upwards [s.eventually_centreImageRankLeak_value e, s'.excess_le_centreImageRankLeak e, s.rational.over] with n a b o N A eq _ _
  simp only [MovingFatPoint₂.pt, Probe.pt_sites, Probe.pt_part, Probe.pt_value, Probe.pt_mass, own, Pi.mul_apply, ← eq] at *
  have ⟨kN, fA, _⟩ := Sys.over_sys.1 o
  have w := mul_pos T.small.weight_pos (T'.frame.isPad.unit_pos n)
  specialize off n
  rw [MovingFatPoint₂.mass] at b ⊢
  generalize T.probe n = p, T'.probe n = q at *
  have := p.on_part; have := p.on_kernel; have := q.on_part; have := q.on_kernel; have := q.pos
  have := p.on_value (S := q.sitesᶜ) (N := N) (A := A) (by sites) (by sites)
  have l := p.value_le kN A
  specialize b (p.part ⊓ N) (p.kernel ⊔ A) (p.value N A ⊓ q.part) (Cut.sys_mul (by sites)).symm (by sites) (by sites)
    (Class.inf _ (p.value_mem kN A) (K.S.V.le q.part_mem)) (by order)
  rw [inf_comm q.part, sup_comm q.kernel, O.centreImageRankLeak_mul (S := q.sitesᶜ) B _ ⟨p.value_mem kN A, Class.inf _ p.part_mem kN, Class.sup _ p.kernel_mem fA, l⟩ q.part_mem
    q.kernel_mem (by sites) (by sites) (by sites) (by sites) (by sites), Cut.excess_inf_sup_of_indep (N := p.part) (by sites)] at b
  grw [a N A rfl (by sites) (by sites)] at b
  linarith

structure Imposes (M : Submod O B u) (s : Multiset Member) : Prop where
  later : ∀ {X ε}, (K.scaled u).Line X → 0 < ε → ∀ᶠ T in fatPointFilter O B u, ∀ᶠ y in terms O B u, letI p := T.pt y.2; letI q := y.1.pt y.2; letI A' := (T.probe y.2).kernel
    ∀ ⦃N A⦄, sys N A = X y.2 → On (p.sites ∪ q.sites ∪ M.S y.2)ᶜ N → On (p.sites ∪ q.sites ∪ M.S y.2)ᶜ A →
      exc (M.Z T y.2 ⊓ N ⊓ q.part) (q.value (p.part ⊓ N) (A' ⊔ A) ⊔ M.Z y.1 y.2 ⊓ (p.part ⊓ N)) ≤ ε * (q.mass * (exc p.part A' * exc N A))
  mass : ∃ Y : ℕ → _, (∀ n, On (M.S n) (Y n) ∧ K.S.V.field (Y n) ∧ sys ⊤ (Y n) = O.prod (s.map (· * .of (u n) (u n)))) ∧ ∀ᶠ T in fatPointFilter O B u, ∀ n R,
    letI p := T.pt n; On (M.S n)ᶜ R → exc p.part (R ⊔ (p.value ⊤ (Y n) ⊔ Y n)) ≤ exc ⊤ (Y n) * exc p.part (R ⊔ M.Z T n)

variable (O B u) in
abbrev Submod.zero : Submod O B u := tensor (R := fun _ => ∅) (fun _ => ⊥) (by simp) (fun _ => Class.bot _) fun _ => Class.bot _

theorem Imposes.zero : Imposes (.zero O B u) 0 :=
  ⟨fun _ e => .of_forall fun _ => .of_forall fun y _ _ _ _ _ => (excess_eq_zero₂.2 (by simp)).trans_le
      (mul_nonneg e.le (mul_nonneg (y.1.pt y.2).mass_pos.le (mul_nonneg (exc_nonneg ..) (exc_nonneg ..)))),
    fun _ => ⊥, fun _ => ⟨Class.bot _, Class.bot _, by simp [Origin.prod, Sys.one_def]⟩, .of_forall fun _ _ _ _ => by simpa using excess_mono₃ le_rfl le_sup_left⟩

theorem Imposes.sup (h : Imposes M s) (k : Imposes N t) (d : ∀ n, Disjoint (M.S n) (N.S n)) : Imposes (M.sup N) (s + t) := by
  constructor
  · intro X ε l e
    filter_upwards [h.1 l (half_pos e), k.1 l (half_pos e), M.holds, N.holds] with T a b x y
    filter_upwards [a, b, terms_off fun n => (T.pt n).countable.union ((M.countable n).union (N.countable n))] with ⟨T', n⟩ a b _ P A eq _ _
    have := (x n).on; have := (y n).on
    simp only [sup_Z, sup_S] at *
    rw [Indep.sup_inf (by apart) (by apart), Indep.sup_inf (Q := (T'.pt n).part) (.inf_left (by apart) (by apart)) (.inf_left (by apart) (by apart)),
      ← add_halves ε, add_mul]
    refine (excess_sup_le₂ ..).trans (add_le_add (.trans ?_ (a eq (by sites) (by sites))) (.trans ?_ (b eq (by sites) (by sites)))) <;> exact excess_mono₃ le_rfl (by order)
  obtain ⟨⟨X, x, a⟩, Y, y, b⟩ := And.intro h.2 k.2
  refine ⟨fun n => X n ⊔ Y n, fun n => ?_, ?_⟩
  · obtain ⟨⟨_, f, e⟩, ⟨_, f', e'⟩, _⟩ := And.intro (x n) (And.intro (y n) (d n))
    exact ⟨by rw [sup_S]; sites, Class.sup _ f f', by rw [Multiset.map_add, O.prod_add, ← e, ← e', Cut.sys_mul (by sites), inf_top_eq]⟩
  filter_upwards [a, b, M.holds, fatPointFilter_off (M.sup N).countable] with T a b z off n R o
  obtain ⟨⟨_, f, -⟩, ⟨_, f', -⟩, _⟩ := And.intro (x n) (And.intro (y n) (d n))
  have := (z n).on
  have : Disjoint (T.pt n).sites (M.S n ∪ N.S n) := off n
  rw [sup_S] at o
  have := value_mono (p := T.pt n) f (Class.sup _ f f') le_sup_left
  have := value_mono (p := T.pt n) f' (Class.sup _ f f') le_sup_right
  have := exc_nonneg ⊤ (X n)
  rw [← inf_top_eq ⊤, Cut.excess_inf_sup_of_indep (by sites), inf_top_eq, mul_assoc, sup_Z, ← sup_assoc R (M.Z T n)]
  grw [← b n _ (by sites), sup_right_comm R (M.Z T n), ← a n _ (by apart)]
  exact excess_mono₃ le_rfl (by order)

theorem Imposes.copy {S} (h : Imposes M s) (g : Move S R) : Imposes (M.copy g) s := by
  constructor
  · intro X ε l e
    filter_upwards [h.1 l e, g.fixes] with T a f
    filter_upwards [a, terms_fst g.fixes, terms_snd l.over] with ⟨T', n⟩ a f' ov N A eq o o'
    dsimp only at *
    have onto (M : (Fun K.k).Sub Unit) : ∃ X, perm (g.g n) X = M := ⟨perm (g.g n)⁻¹ M, by simp⟩
    have off {N : (Fun K.k).Sub Unit} (o : On ((T.pt n).sites ∪ (T'.pt n).sites ∪ g.g n '' M.S n)ᶜ (perm (g.g n) N)) :
        On ((T.pt n).sites ∪ (T'.pt n).sites ∪ M.S n)ᶜ N := by
      rw [← Set.EqOn.image_eq_self (f n), ← Set.EqOn.image_eq_self (f' n)] at o; simpa using on_perm.1 o
    obtain ⟨⟨N, rfl⟩, A, rfl⟩ := And.intro (onto N) (onto A)
    rw [sys_perm] at eq
    have ⟨kN, fA, _⟩ := Sys.over_sys.1 (eq ▸ ov)
    simpa [On.fixed (T.pt n).on_part (f n), On.fixed (on_kernel T n) (f n), On.fixed (T'.pt n).on_part (f' n),
      ← (T'.pt n).value_perm (Class.inf _ (T.pt n).part_mem kN) (Class.sup _ (T.probe n).kernel_mem fA) (f' n)] using (excess_perm₂ (g.g n) ..).trans_le (a eq (off o) (off o'))
  obtain ⟨Y, y, a⟩ := h.2
  refine ⟨fun n => perm (g.g n) (Y n), fun n => ⟨On.image (y n).1 _, SubField.perm_mem _ _ (y n).2.1, by simpa using (sys_perm (g.g n) ..).trans (y n).2.2⟩, ?_⟩
  filter_upwards [a, g.fixes] with T a f n R o
  have := a n (perm (g.g n)⁻¹ R) (by simpa [Set.image_compl_eq (Equiv.bijective _), Set.image_image] using On.image o (g.g n)⁻¹)
  rw [← excess_perm₂ (g.g n), ← excess_perm₂ (g.g n) ⊤, ← excess_perm₂ (g.g n) (T.pt n).part] at this
  simpa [On.fixed (T.pt n).on_part (f n), ← (T.pt n).value_perm (Class.top _) (y n).2.1 (f n), perm_mul] using this

variable (O u) in
structure KernelQuotientStep (m : Member) where
  d : ℕ → Factor K.S.V.const K.S.V.field
  half (n) : (d n).IsHalf
  eq (n) : sys ⊤ (d n).A = O.prod {m * .of (u n) (u n)}
  plain : Plain u fun n => sys ⊤ (d n).A

namespace KernelQuotientStep
variable (B) (e : KernelQuotientStep O u m)

abbrev kernel : Submod O B u := tensor (fun n => (e.d n).A) (fun n => (e.d n).countable) (fun n => (e.d n).mem_A) fun n => (e.d n).on_A

def fibre : Fibre O B u e.d :=
  (e.kernel B).fibre (by simpa only [(e.half _).top] using e.plain) (fun n => ⟨(e.half n).top, (e.half n).half⟩) fun n => (e.d n).c.disjoint

def part : Submod O B u := (e.fibre B).pull

@[simp] theorem fibre_S (n) : (e.fibre B).S n = ∅ := sdiff_self (a := (e.d n).T)
@[simp] theorem fibre_Z (T n) : (e.fibre B).Z T n = (T.pt n).part ⊓ (e.d n).A := rfl
@[simp] theorem part_S (n) : (e.part B).S n = (e.d n).T ∪ (e.d n).c.new := by simp [part]
@[simp] theorem part_Z (T n) : (e.part B).Z T n = (e.d n).ideal (T.pt n) := rfl

theorem imposes : Imposes (e.part B) {m} := by
  constructor
  · intro X ε l p
    replace p := exists_split p 2; obtain ⟨ε, rfl, p⟩ := p
    have x := e.plain.mul (.line l)
    filter_upwards [x.serves, fatPointFilter_off fun n => (e.d n).countable_sites] with T s off
    filter_upwards [eventually_value_vanishes_of_serves x s p, (e.fibre B).eventually_excess_le_fibre (.line ((line_scaled_fatPoint T).mul l)) p, terms_snd l.over,
      terms_off fun n => (T.pt n).countable.union (e.d n).countable_sites] with ⟨T', n⟩ a b ov _ N A eq _ _
    have ⟨_, _, _, _⟩ := (e.d n).facts
    have : Disjoint (T.pt n).sites ((e.d n).T ∪ (e.d n).c.new) := off n
    have := on_kernel T n
    have h := e.half n
    have ⟨kN, fA, _⟩ := Sys.over_sys.1 (eq ▸ ov)
    simp only [part_Z, part_S, KernelQuotientStep.fibre_Z, KernelQuotientStep.fibre_S, Factor.sites, Factor.ideal, Pi.mul_apply, own, ← eq] at *
    obtain ⟨g, t, _⟩ := (T.pt n).exists_basis (R := (T'.pt n).sites ∪ ((e.d n).T ∪ (e.d n).c.new)) (Class.inf _ (T.pt n).part_mem kN)
      (Class.sup _ (T.probe n).kernel_mem fA) ((T'.pt n).countable.union (e.d n).countable_sites)
    specialize a (Cut.sys_mul (by apart)).symm (by apart) (by apart)
    specialize b (Cut.sys_mul (by apart)).symm t (by apart) (by apart) (by apart)
    rw [Cut.excess_inf_sup_of_indep (N := ⊤) (by sites), ← h.basis.rk, inf_left_comm, sup_left_comm] at a
    rw [Cut.excess_inf_sup_of_indep (A := (T.probe n).kernel) (by apart)] at b
    rw [two_mul, add_mul]
    refine (excess_triangle₄ ..).trans (add_le_add (le_of_mul_le_mul_left ?_ (e.d n).rk_pos) ((excess_mono₃ le_rfl (sup_le_sup_left (inf_le_inf_left _ t.le) _)).trans b))
    rw [Factor.pull, ← Factor.down_inf _ (by apart), ← Factor.down_inf _ (by apart), Factor.rank_mul_excess_down _ (by apart) (by apart), Indep.sup_inf (Q := N) (by apart) (by apart),
      Indep.sup_inf (Q := (T'.pt n).part) (by apart) (by apart), h.top]
    grw [inf_le_left (b := (e.d n).g), excess_sup_sup, (T.pt n).value_le (Class.top _) (e.d n).mem_A kN fA le_rfl, a, excess_eq_zero₂.2 (show _ ⊓ _ ⊓ _ ⊓ _ ≤ _ by order)]
    linarith
  refine ⟨fun n => (e.d n).A, fun n => ⟨e.part_S B n ▸ On.inl (e.d n).on_A, (e.d n).mem_A, e.eq n⟩, ?_⟩
  filter_upwards [fatPointFilter_off fun n => (e.d n).countable_sites] with T off n R o
  rw [part_Z, (e.half n).excess_sup_ideal_eq_two_mul (T.tight n) (off n) (by simpa using o), ← (e.half n).basis.rk, (e.half n).half]
  linarith

end KernelQuotientStep
end RankTwoForms.Diagonals
