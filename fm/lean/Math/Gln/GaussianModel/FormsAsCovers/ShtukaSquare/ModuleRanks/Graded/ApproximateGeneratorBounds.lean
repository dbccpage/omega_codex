import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.ApproximateGeneratorsCertificate
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.LargeSubrings
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.BoundaryRemoval
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ExteriorProduct

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations.Laurent QuaternionForms Submodule Filter
open scoped ENNReal NNReal
variable {R Ω Λ κ J : Type} [Sections R] [Fintype Ω] [Ring Λ] {Y : Space R} {A B C : Ω → Set (ℚ × R)} {𝔞 : Set (ℚ × R)} {w : ℚ} {𝓣 : Finset ℚ} {r ε : ℝ≥0∞} {f : R}

theorem eventually_rspan (sub : 𝔞 ⊆ (sections R).all) (m : f ∈ rspan 𝔞 w) : ∀ᶠ 𝓡 in (sections R).large, f ∈ 𝓡.sec w ∧
    ∀ ⦃N : SubquotientModule₂ ℚ R Λ⦄ ⦃Z⦄, N.Over 𝓡 → N.Stable 𝓡 Z → ∀ T, ∀ ξ ∈ Z (T - w), N.act (T - w) T f ξ ∈ N.ideal 𝔞 Z T := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨p, m, s, k, rfl⟩ := m
    filter_upwards [Graded.eventually_mem (sub m), Graded.eventually_mem (𝓐 := sections R) (a := w - p.1) (s := s) (by simpa [sections] using k)] with 𝓡 a b
    refine ⟨by simpa using 𝓡.mul_mem a b, fun N Z h z T ξ x => ?_⟩
    rw [← sub_sub_sub_cancel_left _ _ T] at b
    exact h.act_act (Graded.mem_sub a T) b ξ ▸ SubquotientModule₂.mem_ideal m rfl (z b ξ x)
  | zero => exact .of_forall fun _ => ⟨zero_mem _, fun N Z h _ _ _ _ => by simp [h.zero]⟩
  | add _ _ _ _ a b =>
    filter_upwards [a, b] with 𝓡 a b
    exact ⟨add_mem a.1 b.1, fun N Z h z T ξ x => by rw [h.add (by simpa using a.1) (by simpa using b.1)]; exact add_mem (a.2 h z T ξ x) (b.2 h z T ξ x)⟩
  | neg _ _ a =>
    filter_upwards [a] with 𝓡 a
    exact ⟨neg_mem a.1, fun N Z h z T ξ x => by rw [← zero_sub, h.map_sub (zero_mem _) (by simpa using a.1)]; simpa [h.zero] using a.2 h z T ξ x⟩

theorem span_singles [DecidableEq Ω] {N : SubquotientModule₂ ℚ R Λ} {𝓡} (h : N.Over 𝓡) (A : Ω → Set (ℚ × R)) (T) :
    N.span (⋃ ω, moved (Pi.single ω) (A ω)) T = .pi .univ fun ω => N.ideal (A ω) N.top T := by
  simp only [SubquotientModule₂.span, SubquotientModule₂.ideal, iSup_iUnion, iSup_image, ← iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp]
  refine iSup_congr fun ω => biSup_congr fun p _ => ?_
  congr 1; ext ξ i; by_cases e : i = ω <;> simp [e, h.zero]

theorem spanOf_singles [DecidableEq Ω] (A : Ω → Set (ℚ × R)) (T) : spanOf (fun t : ℚ => Y.Γ t) (⋃ ω, moved (Pi.single ω) (A ω)) T = directSumIdeal Y A T := by
  simp only [spanOf, directSumIdeal, idealInDegree, Space.im, Space.times, iSup_iUnion, iSup_image, ← iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp, Rat.cast_sub]
  refine iSup_congr fun ω => biSup_congr fun p _ => ?_
  congr 1; ext ξ i; by_cases e : i = ω <;> simp [e]

theorem thick_ideal {N : SubquotientModule₂ ℚ R Λ} {𝓡 G m 𝔞 𝔟} (h : (N.mod N.top ⊥).Thick 𝓡 G Y {0} m) (a : 𝔞 ⊆ 𝓡.all) (b : 𝔟 ⊆ 𝓡.all) (T) :
    G (N.ideal 𝔞 N.top T) (N.ideal 𝔟 N.top T) ≤ m * Y.G (idealInDegree Y 𝔞 T) (idealInDegree Y 𝔟 T) := by
  have := h.le (Gen := ⋃ ω : Unit, moved (Pi.single ω) 𝔞) (Rel := ⋃ ω, moved (Pi.single ω) 𝔟) T (by
    rintro _ (⟨_, ⟨_, rfl⟩, p, m, rfl⟩ | ⟨_, ⟨_, rfl⟩, p, m, rfl⟩) _; exacts [a m, b m])
  rw [span_singles h.1, span_singles h.1, Finset.sum_singleton, spanOf_singles, spanOf_singles] at this
  simpa [directSumIdeal] using! this

variable (Y A B C w 𝓣 ε) in
structure Serves (Λ : Type) [Ring Λ] (𝓡 : Graded ℚ R) (u : κ → Ω → R) : Prop where
  mem (k ω) : u k ω ∈ 𝓡.sec w
  inside (k ω) ⦃N : SubquotientModule₂ ℚ R Λ⦄ ⦃Z : ℚ → Submodule Λ N.V⦄ : N.Over 𝓡 → N.Stable 𝓡 Z → ∀ T, ∀ ξ ∈ Z (T - w), N.act (T - w) T (u k ω) ξ ∈ N.ideal (C ω) Z T
  onto {N : SubquotientModule₂ ℚ R Λ} {G : Gauge Λ} {m : ℝ≥0} : (N.mod N.top ⊥).Thick 𝓡 G Y {0} m → ∀ T ∈ 𝓣, G (.pi .univ fun ω => N.ideal (A ω) N.top T)
    ((⨆ k, (N.top (T - w)).map (.pi fun ω => N.act (T - w) T (u k ω))) ⊔ .pi .univ fun ω => N.ideal (B ω) N.top T) ≤ m * ε

theorem eventually_serves [Finite κ] {u : κ → Ω → R} (sub : ∀ ω, A ω ∪ B ω ∪ C ω ⊆ (sections R).all) (count : ∀ ω, (A ω ∪ B ω ∪ C ω).Countable)
    (mem : ∀ k ω, u k ω ∈ rspan (C ω) w) (le : ∀ T ∈ 𝓣, Y.G (directSumIdeal Y A T) (cols Y u (T - w) ⊔ directSumIdeal Y B T) ≤ ε) : ∀ᶠ 𝓡 in (sections R).large, Serves Y A B C w 𝓣 ε Λ 𝓡 u := by
  classical
  filter_upwards [eventually_all.2 fun ω => Graded.eventually_subset (sub ω) (count ω),
    eventually_all.2 fun k => eventually_all.2 fun ω => eventually_rspan (Λ := Λ) (Set.subset_union_right.trans (sub ω)) (mem k ω)] with 𝓡 sub h
  refine ⟨(h · · |>.1), (h · · |>.2), fun {N G m} thick T mT => le_trans ?_ (mul_le_mul_right (le T mT) _)⟩
  have single {p} (m : p ∈ 𝓡.all) (ω i : Ω) : (Pi.single ω p.2 : Ω → R) i ∈ 𝓡.sec p.1 := by rw [Pi.single_apply]; split_ifs; exacts [m, zero_mem _]
  have := thick.le (Gen := ⋃ ω, moved (Pi.single ω) (A ω)) (Rel := .range (fun k => (w, u k)) ∪ ⋃ ω, moved (Pi.single ω) (B ω)) T (by
    rintro _ (⟨_, ⟨ω, rfl⟩, p, m, rfl⟩ | ⟨k, rfl⟩ | ⟨_, ⟨ω, rfl⟩, p, m, rfl⟩) i
    exacts [single (sub ω (.inl (.inl m))) ω i, (h k i).1, single (sub ω (.inl (.inr m))) ω i])
  rw [← Rat.cast_sub]
  rwa [SubquotientModule₂.span.eq_1 _ (_ ∪ _), iSup_union, ← SubquotientModule₂.span.eq_1 _ (⋃ _, _), span_singles thick.1, span_singles thick.1, Finset.sum_singleton, sub_zero, spanOf.eq_1 _ (_ ∪ _), iSup_union,
    ← spanOf.eq_1 (fun t : ℚ => Y.Γ t) (⋃ _, _), spanOf_singles, spanOf_singles, iSup_range, iSup_range, show Submodule.pi .univ (fun _ : Ω => (N.mod N.top ⊥).bot T) = ⊥ from pi_univ_bot,
    sup_bot_eq] at this

theorem Cert.eventually_le (h : Cert Y A B C {w} 𝓣 r ε) (sub : ∀ ω, A ω ∪ B ω ∪ C ω ⊆ (sections R).all) (count : ∀ ω, (A ω ∪ B ω ∪ C ω).Countable) :
    ∀ᶠ 𝓡 in (sections R).large, ∀ ⦃N : SubquotientModule₂ ℚ R Λ⦄ ⦃G m⦄, N.Over 𝓡 → (N.mod N.top ⊥).Thick 𝓡 G Y {0} m → ∀ T ∈ 𝓣,
      ∑ ω, G (N.ideal (A ω) N.top T) (N.ideal (B ω) N.top T ⊔ N.ideal (C ω) N.bot T) ≤ m * ε + r * N.len G (T - w) := by
  obtain ⟨w, rfl, κ, _, u, card, mem, le⟩ := h
  filter_upwards [eventually_serves (Λ := Λ) sub count mem le] with 𝓡 h N G m laws thick T mT
  rw [← G.pi]
  refine (G.triangle ..).trans (add_le_add (h.onto thick T mT) ((G.sup_le_add ..).trans ((add_le_of_nonpos_right (G.eq_zero (Submodule.pi_mono fun _ _ => le_sup_left)).le).trans ?_)))
  refine (G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (N.len G (T - w)) fun k _ => ?_).trans (by simpa using mul_le_mul_left card _))
  refine le_trans (G.mono ?_ (map_le_iff_le_comap.2 fun ξ m ω _ => mem_sup_right (h.inside k ω laws laws.bot T ξ m))) (G.map_le (.pi fun ω => N.act (T - w) T (u k ω)) ..)
  exact map_le_iff_le_comap.2 fun ξ m => ⟨_, ⟨ξ, m, rfl⟩, funext fun ω => laws.act_one (by simpa using h.mem k ω) ξ⟩

theorem exists_swap_const {ι : Type} [Countable ι] (g : 𝔖) (s : ι → R) : ∃ θ : (consts R)ˣ, ∀ i, θ.1.1 * s i = g • s i * θ.1.1 := by
  obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range s)
  obtain ⟨θ, m, u, -, e⟩ := CField.swaps_const g ∅ x Set.countable_empty (by simp)
  obtain ⟨θ', inv⟩ := (Const.isUnit_coe (c := .mk θ m) |>.1 u).exists_right_inv
  have inv : θ * θ' = 1 := congrArg Const.val inv
  exact ⟨⟨⟨θ, m⟩, ⟨θ', θ'.mem⟩, Subtype.ext inv, Subtype.ext (mul_eq_one_symm inv)⟩, fun k => let ⟨n, h⟩ := sub ⟨k, rfl⟩; h ▸ e n⟩

theorem Cert.exists_off (h : Cert Y A B C {w} 𝓣 r ε) (count : ∀ ω, (A ω ∪ B ω ∪ C ω).Countable) {Z : Set Site} (c : Z.Countable) (off : ∀ ω, ∀ p ∈ A ω ∪ B ω ∪ C ω, Lies Zᶜ p.2) :
    ∃ (κ : Type) (_ : Fintype κ) (u : κ → Ω → R), Fintype.card κ ≤ r ∧ Lies Zᶜ u ∧ (∀ k ω, u k ω ∈ rspan (C ω) w) ∧ ∀ T ∈ 𝓣, Y.G (directSumIdeal Y A T) (cols Y u (T - w) ⊔ directSumIdeal Y B T) ≤ ε := by
  obtain ⟨w, rfl, κ, _, u, card, mem, le⟩ := h
  have := fun ω => (count ω).to_subtype
  let x (p : Σ ω, ↥(A ω ∪ B ω ∪ C ω)) := p.2.1.2
  obtain ⟨g, fix, lies⟩ := (lies_pi (x := x) |>.2 fun p => off _ _ p.2.2).exists_copy c (Nominal.lies u)
  obtain ⟨θ, e⟩ := exists_swap_const g (Sum.elim x u.uncurry)
  have comm (ω p) (m : p ∈ A ω ∪ B ω ∪ C ω) : Commute (Units.map (consts R).subtype.toMonoidHom θ).1 p.2 := (e (.inl ⟨ω, p, m⟩)).trans (congrArg (· * _) (congrFun fix ⟨ω, p, m⟩))
  have inv (ξ : Y.Amb) : θ.1.1 • θ⁻¹.1.1 • ξ = ξ := by rw [← mul_smul, ← Subring.coe_mul]; simp
  refine ⟨κ, ‹_›, g • u, card, lies, fun k ω => rspan_induction (DistribSMul.toAddMonoidHom R g) _ (fun p m s k => ?_) (mem k ω), fun T m =>
    le_trans (Y.G.mono ?_ ?_) ((Y.G.map_le ((Y.act θ.1.1).compLeft Ω) ..).trans (le T m))⟩
  · simpa [show g • p.2 = p.2 from congrFun fix ⟨ω, p, .inr m⟩] using mul_mem_rspan m (Image.copy_mem g k)
  · exact fun ξ m => ⟨θ⁻¹.1.1 • ξ, fun ω _ =>
      left_smul_mem_generatedSubmodule (fun p m => Set.mem_of_eq_of_mem (comm ω p (.inl (.inl m))).units_inv_left (const_mem_rspan m θ⁻¹.1.2)) (m ω trivial), funext fun _ => inv _⟩
  rw [Submodule.map_sup]
  refine sup_le_sup (map_le_iff_le_comap.2 (cols_le fun k ξ m => ?_)) (map_le_iff_le_comap.2 fun ξ m ω _ =>
    left_smul_mem_generatedSubmodule (fun p m => Set.mem_of_eq_of_mem (comm ω p (.inl (.inr m))) (const_mem_rspan m θ.1.2)) (m ω trivial))
  rw [Submodule.mem_comap]; convert mem_cols (u := g • u) k (Y.const_smul_mem θ.1.2 m) using 1
  ext ω; simpa [mul_smul] using congrArg (· • ξ) (e (.inr (k, ω)))

variable {𝓡 : Graded ℚ R} {G : Gauge Λ} {ρ : SubquotientModule₂ ℚ R Λ → ℝ≥0∞} {K : ℝ≥0} {Z : Set ℚ} {P : SubquotientModule₂ ℚ R Λ}

variable (Y 𝓡 G Z) in
def IsLow (N : SubquotientModule₂ ℚ R Λ) : Prop := ∃ 𝒢 m, (∀ g ∈ 𝒢, g ∈ Z) ∧ N.Thick 𝓡 G Y 𝒢 m

structure IsLift (𝓡 : Graded ℚ R) (N P : SubquotientModule₂ ℚ R Λ) (u : ℚ → N.V →ₗ[Λ] P.V) : Prop where
  mem (t ξ) : u t ξ ∈ P.top t
  comm {a b : ℚ} {s : R} : s ∈ 𝓡.sec (b - a) → ∀ ξ, u b (N.act a b s ξ) = P.act a b s (u a ξ)

theorem IsLift.stable {N u A} (h : IsLift 𝓡 N P u) (a : N.Stable 𝓡 A) : P.Stable 𝓡 fun t => (A t).map (u t) := by
  rintro _ _ s m _ ⟨ξ, x, rfl⟩; exact ⟨_, a m ξ x, h.comm m ξ⟩

theorem IsLift.isHom {N u A B C} (h : IsLift 𝓡 N P u) (a : (N.mod A B).Over 𝓡) (b : (P.mod P.top C).Over 𝓡) (l : ∀ t, (B t).map (u t) ≤ C t) : (N.mod A B).IsHom (P.mod P.top C) 𝓡 u :=
  ⟨a, b, fun _ => mem_sup_left (h.mem ..), fun _ m => l _ ⟨_, m, rfl⟩, fun m _ => Set.mem_of_eq_of_mem (sub_eq_zero.2 (h.comm m _)) (zero_mem _)⟩

variable (rank : IsRank 𝓡 ρ) (bound : ∀ N, IsLow Y 𝓡 G Z N → ρ N ≤ K * N.mass G 𝓣) (laws : P.Over 𝓡)
include rank laws

theorem peel {N : SubquotientModule₂ ℚ R Λ} {u : κ → _} (h : ∀ k, IsLift 𝓡 N P (u k)) (src : N.Over 𝓡) {C} (c : P.Stable 𝓡 C) (l : ∀ k t, (N.bot t).map (u k t) ≤ C t) (s : Finset κ) :
    ρ (P.mod P.top C) ≤ s.card * ρ N + ρ (P.mod P.top fun t => C t ⊔ ⨆ k ∈ s, (N.top t).map (u k t)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s n i =>
    have := rank.le_hom ((h k).isHom (A := N.top) (B := N.bot) (C := fun t => C t ⊔ ⨆ k ∈ s, (N.top t).map (u k t))
      src (laws.mod laws.top (c.sup (.iSup fun k => .iSup fun _ : k ∈ s => (h k).stable src.top))) fun t => le_sup_of_le_left (l k t))
    rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_one_mul, add_assoc]
    refine i.trans (add_le_add le_rfl (this.trans_eq (congrArg (fun C => ρ N + ρ (P.mod P.top C)) (funext fun t => ?_))))
    simp only [Finset.iSup_insert, SubquotientModule₂.range, Pi.sup_apply]; ac_rfl

include bound

theorem peel_low {N : SubquotientModule₂ ℚ R Λ} {A} {u : κ → _} (h : ∀ k, IsLift 𝓡 N P (u k)) (low : IsLow Y 𝓡 G Z (N.mod A ⊥)) {C} (c : P.Stable 𝓡 C) (s : Finset κ) :
    ρ (P.mod P.top C) ≤ K * ∑ t ∈ 𝓣, G (⨆ k ∈ s, (A t).map (u k t)) (C t) + ρ (P.mod P.top fun t => C t ⊔ ⨆ k ∈ s, (A t).map (u k t)) := by
  classical
  obtain ⟨𝒢, m, sub, thick⟩ := low
  have st (k) := (h k).stable (A := A) thick.top
  induction s using Finset.induction with
  | empty => simp
  | insert k s n i =>
    have o := laws.mod laws.top (c.sup (.iSup fun k => .iSup fun _ : k ∈ s => st k))
    have small := bound _ ⟨𝒢, m, sub, SubquotientModule₂.Covers.thick (N' := P.mod (fun t => (A t).map (u k t)) fun t => C t ⊔ ⨆ k ∈ s, (A t).map (u k t)) thick
      ⟨u k, ⟨thick.1, o.sub (st k), fun m => mem_sup_left ⟨_, m, rfl⟩, fun _ m => by rw [(mem_bot _).1 m, map_zero]; exact zero_mem _,
      fun m _ => Set.mem_of_eq_of_mem (sub_eq_zero.2 ((h k).comm m _)) (zero_mem _)⟩, fun _ => G.eq_zero le_sup_left⟩⟩
    simp only [Finset.iSup_insert, sup_comm ((A _).map (u k _)), G.sup_left, Finset.sum_add_distrib, mul_add, add_assoc, ← sup_assoc]
    exact i.trans (add_le_add le_rfl ((rank.ext o (st k) fun t => map_le_iff_le_comap.2 fun _ _ => (h k).mem ..).trans (add_le_add
      (small.trans (mul_le_mul_right (Finset.sum_le_sum fun t _ => G.mono (o.sub (st k)).part_le (sup_comm ..).le) _)) le_rfl)))

theorem filtered [Fintype J] [LinearOrder J] {N : J → SubquotientModule₂ ℚ R Λ} {κ : J → Type} [∀ j, Fintype (κ j)] {u : ∀ j, κ j → _} (h : ∀ j k, IsLift 𝓡 (N j) P (u j k))
    (src : ∀ j, (N j).Over 𝓡) (low : ∀ j, IsLow Y 𝓡 G Z ((N j).mod (N j).bot ⊥)) :
    let I (j t) := ⨆ k, ((N j).top t).map (u j k t)
    ρ P ≤ ∑ j, (K * ∑ t ∈ 𝓣, G (⨆ k, ((N j).bot t).map (u j k t)) (P.bot t ⊔ ⨆ i > j, I i t) + Fintype.card (κ j) * ρ (N j)) + ρ (P.quot fun t => ⨆ j, I j t) := by
  intro I
  suffices ∀ s : Finset J, ρ P ≤ ∑ j ∈ s, (K * ∑ t ∈ 𝓣, G (⨆ k, ((N j).bot t).map (u j k t)) (P.bot t ⊔ ⨆ i ∈ s, ⨆ _ : i > j, I i t) + Fintype.card (κ j) * ρ (N j)) +
    ρ (P.mod P.top fun t => P.bot t ⊔ ⨆ j ∈ s, I j t) by simpa only [Finset.mem_univ, iSup_true] using! this .univ
  intro s
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert j s l i =>
    have c : P.Stable 𝓡 fun t => P.bot t ⊔ ⨆ j ∈ s, I j t := laws.bot.sup (.iSup fun j => .iSup fun _ => .iSup fun k => (h j k).stable (src j).top)
    have one := peel_low rank bound laws (h j) (low j) c .univ
    have two := peel rank laws (h j) (src j) (c.sup (.iSup fun k => (h j k).stable (src j).bot)) (fun k t => le_sup_of_le_right (le_iSup_of_le k le_rfl)) .univ
    simp only [Finset.mem_univ, iSup_true] at one two
    have three := rank.mod_le (N := P.mod P.top fun t => P.bot t ⊔ ⨆ i ∈ insert j s, I i t)
      (laws.mod laws.top (laws.bot.sup (.iSup fun j => .iSup fun _ => .iSup fun k => (h j k).stable (src j).top))) laws.top
      ((c.sup (.iSup fun k => (h j k).stable (src j).bot)).sup (.iSup fun k => (h j k).stable (src j).top)) le_sup_left le_sup_left fun t => inf_le_right.trans <| by
        dsimp only; rw [Finset.iSup_insert, sup_comm (I j t), ← sup_assoc]; exact sup_le_sup_right le_sup_left _
    refine i.trans ((add_le_add le_rfl (one.trans (add_le_add le_rfl (two.trans (add_le_add le_rfl three))))).trans (le_of_eq ?_))
    rw [Finset.sum_insert fun m => (l j m).false, ← add_assoc (K * _ : ℝ≥0∞), ← add_assoc, add_comm (∑ _ ∈ s, _)]
    refine congrArg (· + _) (congrArg₂ _ (congrArg (fun x : ℝ≥0∞ => K * x + Fintype.card (κ j) * ρ (N j)) (Finset.sum_congr rfl fun t _ => ?_)) (Finset.sum_congr rfl fun i m => ?_))
    · simp only [Finset.iSup_insert, gt_iff_lt, lt_irrefl, iSup_false, bot_sup_eq]; simp +contextual only [l, iSup_true]
    · simp only [Finset.iSup_insert, gt_iff_lt, (l i m).not_gt, iSup_false, bot_sup_eq]

omit laws in
theorem graded_le [Fintype J] [LinearOrder J] {N : J → SubquotientModule₂ ℚ R Λ} {κ : J → Type} [∀ j, Fintype (κ j)] {u : ∀ j, κ j → _} (h : ∀ j k, IsLift 𝓡 (N j) P (u j k))
    (src : ∀ j, (N j).Over 𝓡) (low : ∀ j, IsLow Y 𝓡 G Z ((N j).mod (N j).bot ⊥)) (thick : IsLow Y 𝓡 G Z P) {A : J → ℚ → Submodule Λ P.V} {η : ℝ≥0∞}
    (top : ∀ t ∈ 𝓣, P.part t ≤ ⨆ j, A j t) (onto : ∀ t ∈ 𝓣, ∀ j, G (A j t) ((⨆ k, ((N j).top t).map (u j k t)) ⊔ (P.bot t ⊔ ⨆ i > j, A i t)) ≤ ε)
    (small : ∀ t ∈ 𝓣, ∑ j, G (⨆ k, ((N j).bot t).map (u j k t)) (P.bot t ⊔ ⨆ i > j, A i t) ≤ η) :
    ρ P ≤ ∑ j, Fintype.card (κ j) * ρ (N j) + K * 𝓣.card * (η + (Fintype.card J + 1) * Fintype.card J * ε) := by
  obtain ⟨𝒢, m, sub, thick⟩ := thick
  let I (j t) := ⨆ k, ((N j).top t).map (u j k t)
  have tail {t} (mt : t ∈ 𝓣) (s : Finset J) (up : ∀ i ∈ s, ∀ j > i, j ∈ s) : G (⨆ i ∈ s, A i t) (P.bot t ⊔ ⨆ i ∈ s, I i t) ≤ Fintype.card J * ε := by
    refine le_trans ?_ (mul_le_mul_left (Nat.cast_le.2 s.card_le_univ) _)
    induction s using Finset.induction_on_min with
    | empty => simp
    | insert j s l i =>
      rw [Finset.card_insert_of_notMem fun m => (l j m).false, Nat.cast_succ, add_one_mul, Finset.iSup_insert, Finset.iSup_insert, sup_comm (A j t), G.sup_left]
      refine add_le_add ((G.anti_right (sup_le_sup_left le_sup_right _)).trans (i fun a m b k =>
        (Finset.mem_insert.1 (up a (by simp [m]) b k)).resolve_left ((l a m).trans k).ne')) ((G.anti_right ?_).trans (onto t mt j))
      exact sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left (biSup_mono fun b k =>
        (Finset.mem_insert.1 (up j (by simp) b k)).resolve_left k.ne')))
  have st := SubquotientModule₂.Stable.iSup fun j => SubquotientModule₂.Stable.iSup fun k => (h j k).stable (src j).top
  have last : ρ (P.quot fun t => ⨆ j, I j t) ≤ K * (𝓣.card • (Fintype.card J * ε)) := (bound _ ⟨𝒢, m, sub, thick.quot st⟩).trans <| mul_le_mul_right
    (Finset.sum_le_card_nsmul _ _ _ fun t mt => (G.mono_left (top t mt)).trans (by simpa only [Finset.mem_univ, iSup_true] using! tail mt .univ (by simp))) _
  have first : ∑ j, ∑ t ∈ 𝓣, G (⨆ k, ((N j).bot t).map (u j k t)) (P.bot t ⊔ ⨆ i > j, I i t) ≤ 𝓣.card • (η + Fintype.card J • (Fintype.card J * ε)) :=
    Finset.sum_comm.trans_le <| Finset.sum_le_card_nsmul _ _ _ fun t mt => (Finset.sum_le_sum fun j _ => G.triangle _ (P.bot t ⊔ ⨆ i > j, A i t) _).trans <|
      Finset.sum_add_distrib.trans_le <| add_le_add (small t mt) <| Finset.sum_le_card_nsmul _ _ _ fun j _ => (G.sup_le_add ..).trans <|
        (add_le_of_nonpos_left (G.eq_zero le_sup_left).le).trans (by simpa only [Finset.mem_filter_univ] using tail mt {i | i > j} (by simpa using fun a (x : j < a) b y => x.trans y))
  refine (filtered rank bound thick.1 h src low).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (add_le_add_left (mul_le_mul_right first _) _) last).trans (le_of_eq (by simp only [nsmul_eq_mul]; ring))

omit laws bound in
variable (Y G Z) in
theorem conj_le {𝔻 R' : Type} [AddCommGroup 𝔻] [Ring R'] {𝓢 : Graded 𝔻 R'} {N : SubquotientModule₂ 𝔻 R' Λ} (o : N.Over 𝓢) {p} {φ φ' : R → R'} (a : 𝓡.Maps 𝓢 p fun _ _ => φ)
    (b : 𝓡.Maps 𝓢 p fun _ _ => φ') {θ θ'} (m : θ ∈ 𝓢.sec 0) (m' : θ' ∈ 𝓢.sec 0) (inv : θ * θ' = 1) (e : ∀ x ∈ 𝓡.all, θ * φ x.2 = φ' x.2 * θ) :
    ρ (N.along p φ') ≤ ρ (N.along p φ) ∧ (IsLow Y 𝓡 G Z (N.along p φ) → IsLow Y 𝓡 G Z (N.along p φ')) := by
  replace m (t : 𝔻) : θ ∈ 𝓢.sec (t - t) := by simpa
  replace m' (t : 𝔻) : θ' ∈ 𝓢.sec (t - t) := by simpa
  let f (t) := N.act (p t) (p t) θ + (1 - N.act (p t) (p t) 1)
  have keep {A} (h : N.Stable 𝓢 A) {t ξ θ} (m : θ ∈ 𝓢.sec (t - t)) (x : ξ ∈ A t) : N.act t t θ ξ + (ξ - N.act t t 1 ξ) ∈ A t := add_mem (h m _ x) (sub_mem x (h (𝓢.one_mem' t) _ x))
  have hom : (N.along p φ).IsHom (N.along p φ') 𝓡 f := ⟨o.pull a, o.pull b, fun x => mem_sup_left (keep o.top (m _) x), fun _ => keep o.bot (m _), fun {s t x ξ} k _ => by
    simp [f, o.act_act (m _) (a.mem k), o.act_act (b.mem k) (m _), e (_, x) k, o.one_act (a.mem k), o.act_one (b.mem k)]⟩
  have onto (t) : N.top (p t) ≤ (N.top (p t)).map (f t) := fun ξ x => ⟨_, keep o.top (m' _) x, by
    simp [f, o.act_act (m _) (m' _), inv, o.one_act (m' _), o.act_one (m _), o.act_one (𝓢.one_mem' _)]⟩
  exact ⟨rank.onto hom fun t => le_sup_of_le_left (hom.tgt.part_le.trans (onto t)), fun ⟨𝒢, m, l, h⟩ =>
    ⟨𝒢, m, l, SubquotientModule₂.Covers.thick h ⟨f, hom, fun t => G.eq_zero (le_sup_of_le_left (onto t))⟩⟩⟩

end FormsAsCovers.Blur.ModuleRanks.Layer
