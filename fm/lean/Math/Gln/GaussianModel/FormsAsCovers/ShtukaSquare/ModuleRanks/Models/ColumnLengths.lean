import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.TriangularRank
import Gln.GaussianModel.AllRanks.Variety.Systems

namespace FormsAsCovers.Blur.ModuleRanks.Models
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal
variable {𝔻 R Λ Λ' Ω : Type} [AddCommGroup 𝔻] [Ring R] [Ring Λ] [Ring Λ'] {𝓢 : Graded 𝔻 R} {N : SubquotientModule₂ 𝔻 R Λ} {N' : SubquotientModule₂ 𝔻 R Λ'} {G : Gauge Λ} {G' : Gauge Λ'} {t : 𝔻}
  {Gen Rel : Set (𝔻 × (Ω → R))} {c c' : ℝ≥0∞}

theorem len_span [Fintype Ω] [DecidableEq Ω] (h : N.Over 𝓢) {E : Ω → Ω → R} (units : Hall.IsUnits E) (const : ∀ i j, E i j ∈ 𝓢.sec 0) (o : Ω)
    (mem : ∀ p ∈ Gen, ∀ ω, p.2 ω ∈ 𝓢.sec p.1) (comm : ∀ p ∈ Gen, ∀ ω i j, Commute (p.2 ω) (E i j)) :
    G (N.span Gen t) ⊥ = Fintype.card Ω * G (N.ideal ((fun p => (p.1, ∑ ω, E ω o * p.2 ω)) '' Gen) N.top t) ⊥ := by
  have one (a : 𝔻) (i j) : E i j ∈ 𝓢.sec (a - a) := by simpa using const i j
  replace mem {p} (m : p ∈ Gen) (ω) : p.2 ω ∈ 𝓢.sec (t - (t - p.1)) := by simpa using mem p m ω
  have key {p} (m : p ∈ Gen) (j ξ) : N.act (t - p.1) t (∑ ω, E ω j * p.2 ω) ξ = ∑ ω, N.act t t (E ω j) (N.act (t - p.1) t (p.2 ω) ξ) := by
    rw [h.map_sum _ fun ω => 𝓢.mul_mem' (one t ω j) (mem m ω)]; simp [h.mul (one t _ j) (mem m _)]
  have pack {p} (m : p ∈ Gen) (j) : ∑ ω, E ω j * p.2 ω ∈ 𝓢.sec (t - (t - p.1)) := sum_mem fun ω _ => 𝓢.mul_mem' (one t ω j) (mem m ω)
  have right {p} (m : p ∈ Gen) (i j k ξ) : N.act (t - p.1) t (∑ ω, E ω i * p.2 ω) (N.act (t - p.1) (t - p.1) (E j k) ξ) =
      if i = j then N.act (t - p.1) t (∑ ω, E ω k * p.2 ω) ξ else 0 := by
    rw [← Module.End.mul_apply, ← h.mul (pack m i) (one _ j k), Finset.sum_mul]
    simp only [(comm p m _ j k).right_comm, units.mul]; split_ifs <;> simp [h.zero]
  generalize eq : N.ideal _ N.top t = I
  have pi : G (.pi .univ fun _ : Ω => I) ⊥ = Fintype.card Ω * G I ⊥ := by simpa using G.pi (fun _ : Ω => I) fun _ => ⊥
  rw [← pi, ← eq]
  refine le_antisymm ((G.mono ?_ (Submodule.map_bot _).le).trans (G.map_le (.pi fun ω => ∑ j, N.act t t (E j ω) ∘ₗ .proj j) _ ⊥))
    ((G.mono ?_ (Submodule.map_bot _).le).trans (G.map_le (.pi fun j => ∑ ω, N.act t t (E ω j) ∘ₗ .proj ω) _ ⊥))
  · refine iSup₂_le fun p m => map_le_iff_le_comap.2 fun ξ i => ⟨fun j => N.act (t - p.1) t (∑ ω, E ω j * p.2 ω) ξ, fun j _ =>
      mem_iSup_of_mem _ (mem_iSup_of_mem (Set.mem_image_of_mem _ m) ⟨_, h.top (one _ o j) ξ i, by simp [right m]⟩), funext fun ω => ?_⟩
    suffices N.act (t - p.1) t (∑ j, E j ω * ∑ ω, E ω j * p.2 ω) ξ = N.act (t - p.1) t (p.2 ω) ξ by
      rw [h.map_sum _ fun j => 𝓢.mul_mem' (one t j ω) (pack m j)] at this; simpa [h.mul (one t _ ω) (pack m _)] using this
    simp [Finset.mul_sum, ← mul_assoc, units.mul, ← Finset.sum_mul, units.sum]
  · rw [← iSup_map_single]
    refine iSup_le fun j => map_le_iff_le_comap.2 (iSup₂_le (Set.forall_mem_image.2 fun p m => map_le_iff_le_comap.2 fun ξ i =>
      ⟨_, mem_iSup_of_mem p (mem_iSup_of_mem m ⟨_, h.top (one _ j o) ξ i, rfl⟩), funext fun k => ?_⟩))
    simp [← key m, right m, Pi.single_apply]

theorem len_span_eq_iSup (N : SubquotientModule₂ 𝔻 R Λ) (G : Gauge Λ) (Gen : Set (𝔻 × (Ω → R))) (t) : G (N.span Gen t) ⊥ = ⨆ S : Finset Gen, G (N.span (Subtype.val '' (S : Set Gen)) t) ⊥ := by
  have mono {A B : Set (𝔻 × (Ω → R))} (l : A ⊆ B) : N.span A t ≤ N.span B t := iSup_le_iSup_of_subset l
  rw [← G.iSup_left (X := fun S : Finset Gen => N.span (Subtype.val '' (S : Set Gen)) t) (Monotone.directed_le fun _ _ l => mono (Set.image_mono (Finset.coe_subset.2 l)))]
  exact congrArg (G · ⊥) (le_antisymm (iSup₂_le fun p m => le_iSup_of_le {⟨p, m⟩} (by simp [SubquotientModule₂.span])) (iSup_le fun _ => mono (Subtype.coe_image_subset _ _)))

abbrev image (N : SubquotientModule₂ 𝔻 R Λ) (t : 𝔻) (p : 𝔻 × R) : Submodule Λ N.V := (N.top (t - p.1)).map (N.act (t - p.1) t p.2)

abbrev ofSpace (R : Type) [Ring R] {V : Type} [AddCommGroup V] [Module Λ V] [Module R V] [SMulCommClass R Λ V] (Γ : 𝔻 → Submodule Λ V) : SubquotientModule₂ 𝔻 R Λ :=
  ⟨V, fun _ _ => DistribSMul.toLinearMap Λ V, Γ, ⊥⟩

theorem over_ofSpace {V : Type} [AddCommGroup V] [Module Λ V] [Module R V] [SMulCommClass R Λ V] {Γ : 𝔻 → Submodule Λ V}
    (h : ∀ ⦃a b s⦄, s ∈ 𝓢.sec (b - a) → ∀ ξ ∈ Γ a, s • ξ ∈ Γ b) : (ofSpace R Γ).Over 𝓢 :=
  ⟨⟨fun _ _ => LinearMap.ext (add_smul _ _), fun _ _ => LinearMap.ext (mul_smul _ _)⟩, h, by simp [SubquotientModule₂.Stable]⟩

theorem len_eq [Finite Ω] (h : N.Over 𝓢) (h' : N'.Over 𝓢)
    (units : ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (Z : Set R), Z.Finite → ∃ E : Ω → Ω → R, Hall.IsUnits E ∧ ∀ i j, E i j ∈ 𝓢.sec 0 ∧ ∀ z ∈ Z, Commute z (E i j))
    (bound : ∀ (ι : Type) [Fintype ι] (q : Option ι → 𝔻 × R), (∀ k, q k ∈ 𝓢.all ∧ (q k).2 ≠ 0) →
      c * G (image N t (q none)) (⨆ k : ι, image N t (q k)) ≤ c' * G' (image N' t (q none)) (⨆ k : ι, image N' t (q k)))
    (total : c * G (N.part t) ⊥ = c' * G' (N'.part t) ⊥) (fin : c' * G' (N'.part t) ⊥ ≠ ∞) (mem : ∀ p ∈ Gen ∪ Rel, ∀ ω, p.2 ω ∈ 𝓢.sec p.1) :
    c * G (N.span Gen t) (N.span Rel t) = c' * G' (N'.span Gen t) (N'.span Rel t) := by
  classical
  have := Fintype.ofFinite Ω
  obtain _ | ne := isEmpty_or_nonempty Ω
  · rw [G.eq_zero (Subsingleton.elim ..).le, G'.eq_zero (Subsingleton.elim ..).le]; simp
  have le (p) (m : p ∈ 𝓢.all) (𝔟) (sub : 𝔟 ⊆ 𝓢.all) (f : 𝔟.Finite) :
      c * G (N.ideal {p} N.top t) (N.ideal 𝔟 N.top t) ≤ c' * G' (N'.ideal {p} N'.top t) (N'.ideal 𝔟 N'.top t) := by
    have same {Λ : Type} [Ring Λ] {N : SubquotientModule₂ 𝔻 R Λ} (h : N.Over 𝓢) : N.ideal 𝔟 N.top t = ⨆ q : {q ∈ 𝔟 | q.2 ≠ 0}, image N t q :=
      le_antisymm (iSup₂_le fun q m => if z : q.2 = 0 then by simp [z, h.zero] else le_iSup_of_le ⟨q, m, z⟩ le_rfl) (iSup_le fun q => le_iSup₂_of_le q.1 q.2.1 le_rfl)
    rw [same h, same h', SubquotientModule₂.ideal, SubquotientModule₂.ideal, iSup_singleton, iSup_singleton]
    by_cases z : p.2 = 0; · simp [z, h.zero]
    have := (f.sep (·.2 ≠ 0)).fintype
    exact bound {q ∈ 𝔟 | q.2 ≠ 0} (·.elim p (·.1)) (Option.forall.2 ⟨⟨m, z⟩, fun q => ⟨sub q.2.1, q.2.2⟩⟩)
  have rows {𝔞 𝔟} (a : 𝔞 ⊆ 𝓢.all) (b : 𝔟 ⊆ 𝓢.all) (f : 𝔟.Finite) : c * G (N.ideal 𝔞 N.top t) (N.ideal 𝔟 N.top t) ≤ c' * G' (N'.ideal 𝔞 N'.top t) (N'.ideal 𝔟 N'.top t) := by
    rw [SubquotientModule₂.ideal.eq_1 N 𝔞, SubquotientModule₂.ideal.eq_1 N' 𝔞, iSup_subtype', iSup_subtype' (p := (· ∈ 𝔞))]
    refine Grand.Variety.gauge_compare fun p S => ?_
    simpa only [SubquotientModule₂.ideal, iSup_union, iSup_image, iSup_singleton, Finset.sup_eq_iSup, Finset.mem_coe] using
      le p (a p.2) _ (Set.union_subset ((Subtype.coe_image_subset 𝔞 S).trans a) b) ((S.finite_toSet.image _).union f)
  have part {Λ : Type} [Ring Λ] {N : SubquotientModule₂ 𝔻 R Λ} (h : N.Over 𝓢) {a s ξ} (m : s ∈ 𝓢.sec a) (i : ξ ∈ N.top (t - a)) : N.act (t - a) t s ξ ∈ N.part t :=
    have m : s ∈ 𝓢.sec (t - (t - a)) := by simpa
    ⟨_, h.top m ξ i, LinearMap.congr_fun (h.one_mul m) ξ⟩
  have split {Λ : Type} [Ring Λ] {N : SubquotientModule₂ 𝔻 R Λ} (h : N.Over 𝓢) (G : Gauge Λ) {𝔞} (a : 𝔞 ⊆ 𝓢.all) :
      G (N.ideal {(0, 1)} N.top t) (N.ideal 𝔞 N.top t) + G (N.ideal 𝔞 N.top t) ⊥ = G (N.part t) ⊥ := by
    rw [SubquotientModule₂.ideal, iSup_singleton, sub_zero]; exact G.add_of_le (iSup₂_le fun p m => map_le_iff_le_comap.2 fun _ => part h (a m)) bot_le
  have same {F : Set (𝔻 × (Ω → R))} (sub : F ⊆ Gen ∪ Rel) : c * G (N.span F t) ⊥ = c' * G' (N'.span F t) ⊥ := by
    rw [len_span_eq_iSup, len_span_eq_iSup N', ENNReal.mul_iSup, ENNReal.mul_iSup]
    refine iSup_congr fun S => ?_
    have f := S.finite_toSet.image Subtype.val
    replace mem (p) (m : p ∈ Subtype.val '' (S : Set F)) := mem p (sub (Subtype.coe_image_subset _ _ m))
    generalize Subtype.val '' (S : Set F) = F at f mem
    obtain ⟨E, u, k⟩ := units Ω _ (f.biUnion fun p _ => Set.finite_range p.2)
    have comm (p m ω i j) := (k i j).2 _ (Set.mem_biUnion (x := p) m ⟨ω, rfl⟩)
    rw [len_span h u (k · · |>.1) ne.some mem comm, len_span h' u (k · · |>.1) ne.some mem comm, mul_left_comm, mul_left_comm c']
    have a : (fun p => (p.1, ∑ ω, E ω ne.some * p.2 ω)) '' F ⊆ 𝓢.all :=
      Set.image_subset_iff.2 fun p m => (𝓢.sec _).sum_mem fun ω _ => by simpa using 𝓢.mul_mem (k ..).1 (mem p m ω)
    refine congrArg _ (le_antisymm (by simpa [SubquotientModule₂.ideal.eq_1 _ ∅] using rows a (Set.empty_subset _) Set.finite_empty) ?_)
    rw [← split h' G' a, mul_add] at total fin; rw [← split h G a, mul_add] at total
    exact (ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.1 fin).1).1 (total.ge.trans (add_le_add (rows (Set.singleton_subset_iff.2 𝓢.one_mem) a (f.image _)) le_rfl))
  have finite : c' * G' (N'.span Rel t) ⊥ ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card Ω)) fin) <| by
    rw [mul_left_comm]; gcongr
    exact (G'.mono_left (X := N'.span Rel t) (X' := .pi .univ fun _ : Ω => N'.part t) (iSup₂_le fun p m => map_le_iff_le_comap.2 fun _ i ω _ => part h' (mem p (.inr m) ω) i)).trans_eq
      (show G' (.pi .univ fun _ : Ω => N'.part t) ⊥ = _ by simpa using G'.pi (fun _ : Ω => N'.part t) fun _ => ⊥)
  have := same (Set.union_comm Rel Gen).le
  rw [SubquotientModule₂.span, SubquotientModule₂.span, iSup_union, iSup_union, G.sup_left, G'.sup_left, sup_bot_eq, sup_bot_eq, mul_add, mul_add] at this
  exact (ENNReal.add_right_inj finite).1 ((congrArg (· + _) (same Set.subset_union_right)).symm.trans this)

end FormsAsCovers.Blur.ModuleRanks.Models
