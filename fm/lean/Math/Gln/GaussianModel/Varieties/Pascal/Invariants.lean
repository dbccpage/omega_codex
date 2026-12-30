import Gln.GaussianModel.Varieties.Pascal.SimilarLines
import Gln.GaussianModel.Foundations.Classes.Extension
import Gln.GaussianModel.Foundations.Moduli.Invariant.Line

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Filter Topology Set Function
open GaussianFoundations.Sheaf (box mem_box)

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι κ α μ ν : Type} [Finite ι] [Finite κ] [Finite α] {ε : ℝ} {X Y : Ω.Sub ι} {S : Set Site}

def shuffle (π g : Equiv.Perm Site) : Equiv.Perm Site := cell.permCongr (Equiv.prodShear π.optionCongr fun k => k.elim g 1)

theorem shuffle_part (π g k s) : shuffle π g (part k s) = part (k.map π) (k.elim g 1 s) :=
  congrArg (fun x => cell (Equiv.prodShear π.optionCongr (fun k => k.elim g 1) x)) (cell.symm_apply_apply (k, s))

@[simp] theorem shuffle_base (π g) : perm (shuffle π g) (base X) = base (perm g X) := by
  rw [← along_perm (X := X), along_along]; exact perm_along (on_univ X) fun _ _ => shuffle_part ..

@[simp] theorem shuffle_leg (π g j) : perm (shuffle π g) (leg j X) = leg (π j) X := perm_along (on_univ X) fun _ _ => shuffle_part ..

theorem exists_base (h : ∀ π, perm (shuffle π 1) Y = Y) : ∃ X, base X = Y := by
  obtain ⟨T, c, d, o⟩ := exists_on_union (range (part none)) Y
  have c := (c.image fun s => (cell.symm s).1).preimage (Option.some_injective _)
  obtain ⟨π, apart⟩ := Site.exists_disjoint c c
  refine exists_eq_along (On.of_copy o (by simp [shuffle_part]) (disjoint_image_right.2 (disjoint_left.2 fun s a b => ?_)) (h π))
  obtain ⟨⟨_ | j, s⟩, rfl⟩ := cell.surjective s
  · exact d.ne_of_mem ⟨s, rfl⟩ b rfl
  exact apart.ne_of_mem (a := π j) ⟨_, a, by simp [shuffle]⟩ ⟨j, ⟨_, b, by simp⟩, rfl⟩ rfl

def eval (l : α → Site) (A : α → Ω.Sub Unit) (K : Ω.Sub (α ⊕ ι)) : Ω.Sub ι := (base K).relImage (box fun a => leg (l a) (A a))

theorem rk_eval (l : α → Site) (A) (K : Ω.Sub (α ⊕ ι)) : rk (eval l A K) = meet l A (K.map .fst) - meet l A (K.comap .inl) + rk (K.comap .inr) := by
  rw [eval, rk_relImage, ← Hom.map_map, ← Hom.map_comap, ← Hom.map_comap, Emb.rk_eq]; rfl

theorem dist_eval_le {l l' : α → Site} {A B : α → Ω.Sub Unit} (h : ∀ K, dist (meet l A K) (meet l' B K) ≤ ε) (X : Ω.Sub ι) (K) :
    dist (base X) (eval l' B K) ≤ dist (base X) (eval l A K) + 6 * ε := by
  have e l B : dist (base X) (eval l B K) = rk X + rk (eval l B K) - 2 * rk (eval l B (K ⊓ X.comap .snd)) := by
    rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Emb.rk_eq, inf_comm, show eval l B K ⊓ base X = eval l B (K ⊓ X.comap .snd) by simp [eval, relImage, ← inf_assoc, map_inf_comap]]; ring
  have near (K : Ω.Sub (α ⊕ ι)) : |rk (eval l A K) - rk (eval l' B K)| ≤ 2 * ε := by
    have a := abs_le.1 (h (K.map .fst)); have b := abs_le.1 (h (K.comap .inl))
    rw [rk_eval, rk_eval, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  rw [e, e]; linarith [(abs_le.1 (near K)).1, (abs_le.1 (near (K ⊓ X.comap .snd))).2]

variable (k : SubField Ω) (A : μ → Ω.Sub Unit)

def formulas : Class Ω := (k.toClass.image base.toHom).span fun p : Site × μ => leg p.1 (A p.2)

theorem closed_formulas : (formulas k A).Closed := Class.closed_span _ _

variable {k A}

@[simp] theorem formulas_leg (j m) : formulas k A (leg j (A m)) := Class.span_self _ (fun p : Site × μ => leg p.1 (A p.2)) (j, m)

theorem formulas_base (h : k X) : formulas k A (base X) := Class.le_span _ _ ⟨X, h, rfl⟩

theorem formulas_le {P : Class Ω} (c : P.Closed) (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → P (base X)) (h' : ∀ j m, P (leg j (A m))) : formulas k A ≤ P :=
  c.span_le.2 ⟨fun _ _ _ ⟨_, m, e⟩ => e ▸ h m, fun _ => h' ..⟩

theorem formulas_eval (l : α → Site) (m : α → μ) {K : Ω.Sub (α ⊕ ι)} (h : k K) : formulas k A (eval l (A <| m ·) K) :=
  Class.relImage _ (formulas_base h) (box_mem (by simp))

theorem exists_eval (h : formulas k A Y) (p : 0 < ε) : ∃ (α : Type) (_ : Finite α) (l : α → Site) (m : α → μ) (K : _), k K ∧ dist Y (eval l (A <| m ·) K) < ε := by
  obtain ⟨_, h, d⟩ := Class.closure_iff.1 h ε p
  obtain ⟨n, g, _, ⟨K, m, rfl⟩, rfl⟩ := Class.adjoin_iff_pi.1 h
  exact ⟨Fin n × Unit, inferInstance, (g ·.1 |>.1), (g ·.1 |>.2), K, m, by unfold eval; convert d using 3; ext; simp [Unique.forall_iff]⟩

theorem formulas_shuffle (π g) (h : formulas k A Y) : formulas k A (perm (shuffle π g) Y) :=
  formulas_le ((closed_formulas k A).preimage (perm (shuffle π g))) (fun _ _ _ m => by simpa using formulas_base (k.perm_mem g m)) (by simp) h

variable (k A) in
def invariants : SubField Ω :=
  ⟨(formulas k A).preimage base.toHom, (closed_formulas k A).preimage base, fun g _ h => by simpa using formulas_shuffle 1 g h⟩

theorem invariants_apply : invariants k A X ↔ formulas k A (base X) := .rfl

theorem le_invariants : k ≤ invariants k A := fun _ _ _ => formulas_base

theorem invariants_le {N : SubField Ω} (le : k ≤ N) (h : ∀ ⦃α : Type⦄ [Finite α] (m : α → μ), ∀ ε > 0, ∃ B : α → _, (∀ a, N (B a)) ∧ Alike ε (A <| m ·) B) :
    invariants k A ≤ N := fun ι _ X x => along_mem.1 <| (N.closed ι).closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
  obtain ⟨α, _, l, m, K, mem, d⟩ := exists_eval x (half_pos p)
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (half_pos p) (6 * Nat.card α)
  obtain ⟨B, b, like⟩ := h m δ q
  refine ⟨eval l B K, Class.relImage _ (along_mem.2 (le mem)) (box_mem fun _ => along_mem.2 (b _)), ?_⟩
  linarith [dist_eval_le (like.dist_meet l) X K]

def SameType (c : PartialFieldEmb k Ω') (A : μ → Ω.Sub Unit) (B : μ → Ω'.Sub Unit) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] (l) (m : α → μ) ⦃K⦄, k K → meet l (B <| m ·) (c K) = meet l (A <| m ·) K

structure Carry (c : PartialFieldEmb k Ω') (A : μ → Ω.Sub Unit) (B : μ → Ω'.Sub Unit) where
  all : PartialRankEmbedding (formulas k A) Ω'
  inv : PartialFieldEmb (invariants k A) Ω'
  all_leg (j m) : all (leg j (A m)) = leg j (B m)
  all_base {ι : Type} [Finite ι] {X : Ω.Sub ι} : invariants k A X → all (base X) = base (inv X)
  inv_const {ι : Type} [Finite ι] {X : Ω.Sub ι} : k X → inv X = c X

variable {c : PartialFieldEmb k Ω'} {B : μ → Ω'.Sub Unit}

theorem exists_embedding_base_eq : ∃ u : PartialRankEmbedding ((⊤ : Class Ω).image base.toHom) Ω, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), u (base X) = X := by
  choose f e using fun (ι : Type) [Finite ι] => ((base : Emb Ω Ω).isometry (ι := ι)).injective.hasLeftInverse
  simp only [LeftInverse] at e
  refine ⟨⟨⟨f _, ?_, ?_, ?_⟩, ?_⟩, e _⟩
  · rintro ι _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩; simp only [← Hom.map_inf, e]
  · rintro ι κ _ _ f _ ⟨X, -, rfl⟩; simp only [← Hom.map_map, e]
  · rintro ι κ _ _ f _ ⟨X, -, rfl⟩; simp only [← Hom.map_comap, e]
  · rintro ι _ _ ⟨X, -, rfl⟩; simp [e]

theorem SameType.nonempty [Complete Ω'] (h : SameType c A B) : Nonempty (Carry c A B) := by
  obtain ⟨u, e⟩ := exists_embedding_base_eq (Ω := Ω); obtain ⟨u', e'⟩ := exists_embedding_base_eq (Ω := Ω')
  let c' : PartialRankEmbedding (k.toClass.image base.toHom) Ω' :=
    base.compPEmb (c.toPartialRankEmbedding.comp (u.restrict fun _ _ _ ⟨X, _, e⟩ => ⟨X, trivial, e⟩) (by rintro _ _ _ ⟨X, m, rfl⟩; simpa [e]))
  have same : SameRanks c' (fun p : Site × μ => leg p.1 (A p.2)) fun p => leg p.1 (B p.2) := .of_pi <| by
    rintro n g _ ⟨K, m, rfl⟩
    have pi {Ω : Lin} (A : Fin n → Ω.Sub Unit) : Lin.Sub.pi A = box (A ·.1) := by ext; simp [Unique.forall_iff]
    simpa [c', e, pi, meet] using h (g ·.1 |>.1) (g ·.1 |>.2) m
  obtain ⟨ψ, a, b⟩ : ∃ ψ : PartialRankEmbedding (formulas k A) Ω', (∀ j m, ψ (leg j (A m)) = leg j (B m)) ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, k X → ψ (base X) = base (c X) :=
    ⟨same.extend, fun j m => same.extend_gen (j, m), fun m => (same.extend_const ⟨_, m, rfl⟩).trans (by simp [c', e])⟩
  have comm {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : invariants k A X) (π g) : ψ (perm (shuffle π g) (base X)) = perm (shuffle π g) (ψ (base X)) :=
    PartialRankEmbedding.ext_span (ψ.comp ((perm (shuffle π g)).toPartialRankEmbedding (formulas k A)) fun _ _ _ => formulas_shuffle π g) ((perm (shuffle π g)).compPEmb ψ)
      (by rintro _ _ _ ⟨X, m, rfl⟩; show ψ (perm _ (base X)) = perm _ (ψ _); simp [b, m, c.map_perm g m]) (fun _ => show ψ (perm _ _) = perm _ (ψ _) by simp [a]) x
  have lies {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : invariants k A X) : ∃ Y, base Y = ψ (base X) := exists_base fun π => by simp [← comm x]
  let φ := u'.comp (ψ.comp (base.toPartialRankEmbedding (invariants k A).toClass) fun _ _ _ => id) fun _ _ _ x => (lies x).imp fun _ => .intro trivial
  have r {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : invariants k A X) : ψ (base X) = base (φ X) := by obtain ⟨Y, h⟩ := lies x; show _ = base (u' (ψ (base X))); rw [← h, e']
  exact ⟨ψ, ⟨φ, fun g X x => base.eq_iff.1 (by simpa [r, x] using comm x 1 g)⟩, a, r, fun m => base.eq_iff.1 ((r (le_invariants m)).symm.trans (b m))⟩

namespace Carry
variable (t : Carry c A B)

theorem all_eval (l : α → Site) (m : α → μ) {K : Ω.Sub (α ⊕ ι)} (h : k K) : t.all (eval l (A <| m ·) K) = eval l (B <| m ·) (c K) := by
  rw [eval, t.all.map_relImage (formulas_base h) (box_mem (by simp)), t.all_base (le_invariants h), t.inv_const h, box_eq,
    t.all.map_reindex _ (Class.pi _ (by simp)), t.all.map_pi (by simp)]
  simp only [t.all_leg, eval, box_eq]

theorem dist_eval (x : invariants k A X) (l : α → Site) (m : α → μ) {K} (h : k K) :
    dist (base (t.inv X)) (eval l (B <| m ·) (c K)) = dist (base X) (eval l (A <| m ·) K) := by
  rw [← t.all_base x, ← t.all_eval l m h, t.all.dist_eq x (formulas_eval l m h)]

theorem inv_mem {k' : SubField Ω'} {C : ν → Ω'.Sub Unit} (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → k' (c X)) (b : ∀ m, B m ∈ range C) (x : invariants k A X) :
    invariants k' C (t.inv X) := by
  rw [invariants_apply, ← t.all_base x]
  refine (formulas_le (t.all.closed_preimage (closed_formulas k A) (closed_formulas k' C)) (fun _ _ _ m => ⟨formulas_base m, ?_⟩) (fun j m => ?_) x).2
  · simpa only [t.all_base (le_invariants m), t.inv_const m] using formulas_base (h m)
  · obtain ⟨n, e⟩ := b m; simp [t.all_leg, ← e]

end Carry

variable [Complete Ω]

variable (k A) in
theorem exists_shadow (o : On S X) (c : S.Countable) : ∃ E : GaussianFoundations.Flag (Ω.Sub ι), IsShadow (formulas k A ·) (Flag.ind (base X)).meanOn E ∧
    ∀ s, ∃ Z, invariants k A Z ∧ On S Z ∧ base Z = E s := by
  obtain ⟨E, h⟩ := (supermodular_meanOn (Shadow.lawSupportedIn_ind (base X))).exists_shadow (Flag.isLat_class (formulas k A)) (closed_formulas k A ι)
  have fix π g (f : perm g X = X) s : perm (shuffle π g) (E s) = E s := by
    have inv : shuffle π g * shuffle π⁻¹ g⁻¹ = 1 := Equiv.ext <| cell.surjective.forall.2 (by rintro ⟨_ | j, s⟩ <;> simp [shuffle])
    refine DFunLike.congr_fun (IsShadow.unique (h.map (Flag.Map.isEmb_ofEmb (perm (shuffle π g))) (fun Y => ⟨fun m => ?_, ?_⟩) fun Y => ?_) h) s
    · exact ⟨_, formulas_shuffle π⁻¹ g⁻¹ m, (perm_mul ..).symm.trans (by rw [inv, perm_one])⟩
    · rintro ⟨Y, m, rfl⟩; exact formulas_shuffle π g m
    · rw [Flag.meanOn_ind, Flag.meanOn_ind, ← (perm (shuffle π g) : Emb Ω Ω).rk_eq (_ ⊓ Y), Hom.map_inf, shuffle_base, f]; rfl
  refine ⟨E, h, fun s => ?_⟩
  obtain ⟨Z, e⟩ := exists_base fun π => fix π 1 (by simp) s
  exact ⟨Z, invariants_apply.2 (e ▸ h.mem s), (on_iff c).2 fun g f => by simpa [← e] using fix 1 g (On.fixed o f) s, e⟩

variable (k A X) in
theorem exists_nearest : ∃ Z, invariants k A Z ∧ ∀ Y, formulas k A Y → dist X Z ≤ dist (base X) Y := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨E, h, inv⟩ := exists_shadow k A o c
  obtain ⟨Z, z, -, e⟩ := inv 2⁻¹
  refine ⟨Z, z, fun Y y => ?_⟩
  have := h.max 2⁻¹ y
  rw [← base.dist_eq X, e]; simp only [Flag.meanOn_ind, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂] at this ⊢; linarith

theorem le_of_invariants {s M : ℝ} (y : formulas k A Y) (c : S.Countable) (h : ∀ Z, invariants k A Z → On S Z → rk (Y ⊓ base Z) - s * rk Z ≤ M) (o : On S X) :
    rk (Y ⊓ base X) - s * rk X ≤ M := by
  obtain ⟨E, sh, inv⟩ := exists_shadow k A o c
  have sc := sh.lawSupportedIn_of_supermodular (Flag.isLat_class _) (supermodular_meanOn (Shadow.lawSupportedIn_ind _))
  have i Y : IntervalIntegrable (fun t => rk (E t ⊓ Y)) MeasureTheory.volume 0 1 := Antitone.intervalIntegrable fun _ _ l => rk_mono (inf_le_inf_right _ (E.antitone l))
  have := intervalIntegral.integral_mono_on zero_le_one ((i Y).sub ((i ⊤).const_mul s)) (intervalIntegrable_const (c := M)) fun t _ => by
    obtain ⟨Z, z, o, e⟩ := inv t; simpa [← e, inf_comm] using h Z z o
  rw [intervalIntegral.integral_sub (i Y) ((i ⊤).const_mul s), intervalIntegral.integral_const_mul, Moduli.Invariants.integral_eq sc, Moduli.Invariants.integral_eq sc] at this
  have a := sh.le y
  simp [sh.mean, inf_comm] at a this ⊢; linarith

end GaussianVarieties.Pascal
