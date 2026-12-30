import Gln.GaussianModel.QuaternionForms.Cone.Covers
import Gln.GaussianModel.QuaternionForms.Cone.GaloisExtensionPlaces

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Filter Topology
open GaussianFoundations (Flow)
variable {K L E G : Type} [CField K] [CField L] [OpField E] [Group G] [TopologicalSpace G] {α : Translations K Flow.line} {Z : Flow}

theorem eq_of_apply (β : Translations L G) {σ τ : G} (h : ∀ a, β σ a = β τ a) : σ = τ :=
  mul_inv_eq_one.1 (β.faithful _ fun a => by simp [β.mul_apply, h])

variable [IsTopologicalGroup G] [CompactSpace G] {β : Translations L (Flow.line × G)} {i : K →ₒ L}

variable (α β i) in
structure Level (q : Flow.line × G →ₜ* Z) where
  X : α.Extension Z
  j : X.L →ₒ L
  base (a) : j (X.i a) = i a
  equivariant (σ a) : β σ (j a) = j (X.β (q σ) a)

namespace Level
variable {q : Flow.line × G →ₜ* Z} (l : Level α β i q) (x : β.Extends α i (.fst _ G))
set_option linter.unusedSectionVars false

abbrev restrict (z : Special L E) : Special l.X.L E := z.comp l.j fun _ m =>
  let ⟨a, m, e⟩ := l.X.out.mem_consts.1 m; z.finite.const_mem (x.mem_consts.2 ⟨a, m, e ▸ (l.base a).symm⟩)

theorem mem_periods {z : Special L E} {σ} : q σ ∈ l.X.β.periods (l.restrict x z) ↔ ∀ a, z (β σ (l.j a)) = z (l.j a) := by
  simp [Translations.mem_periods, l.equivariant]

theorem restrict_restrict (z : Special L E) : l.X.out.restrict (l.restrict x z) = x.restrict z := Special.ext (by simp [l.base])

end Level

namespace Extends
variable (x : β.Extends α i (.fst _ G))
include x

theorem exists_fixed (q : Flow.line × G →ₜ* Z) (s : Surjective q) (p : ∀ σ, Z.pos (q σ) = Flow.line.pos σ.1) :
    ∃ l : Level α β i q, ∀ a, (∀ σ, q σ = 1 → β σ a = a) → a ∈ range l.j := by
  obtain ⟨S, mem⟩ : ∃ S : ConstSubfield L, ∀ a, a ∈ S ↔ ∀ σ, q σ = 1 → β σ a = a := ⟨⨅ (σ) (_ : q σ = 1), .equalizer (β σ) (.id L) fun _ => β.const σ,
    by simp only [ConstSubfield.mem_iInf]; exact fun _ => .rfl⟩
  have fst (σ) : (lineHom Z) (q σ) = σ.1 := p σ
  have one {σ} (e : q σ = 1) : σ.1 = 1 := by rw [← fst, e, map_one]
  obtain ⟨k, base⟩ := OpHom.exists_factor i S.incl fun a => S.exists_incl ((mem _).2 fun σ e => by simp [x.apply_map, one e])
  choose T t using fun z => OpHom.exists_factor ((β (surjInv s z)).comp S.incl) S.incl fun a => S.exists_incl <| (mem _).2 fun σ e => by
    simpa [β.mul_apply] using congrArg (β (surjInv s z)) ((mem _).1 (S.incl_mem a) (surjInv s z * σ * (surjInv s z)⁻¹) (by simp [e]))
  replace t (σ a) : S.incl (T (q σ) a) = β σ (S.incl a) := by
    simpa [t, β.mul_apply] using congrArg (β σ) ((mem _).1 (S.incl_mem a) (surjInv s (q σ) * σ⁻¹) (by simp [surjInv_eq]))
  have quot := (isProperMap_of_comp_of_t2 (g := Z.pos) q.continuous Z.continuous_pos
    (by convert (isProperMap_pos (D := Flow.line)).comp (isProperMap_fst_of_compactSpace (Y := G)) using 1; exact funext p)).isClosedMap.isQuotientMap q.continuous s
  let γ : Translations S.Field Z :=
    { toFun := T
      one_apply a := S.incl.injective (by rw [← map_one q, t, β.one_apply])
      mul_apply := s.forall₂.2 fun σ τ a => S.incl.injective (by rw [← map_mul, t, t, t, β.mul_apply])
      const := s.forall.2 fun σ c m => S.incl.injective (by rw [t, β.const σ (by simpa)])
      continuous a := S.incl.isometry.isEmbedding.continuous_iff.2 (quot.continuous_iff.2 ((β.continuous _).congr fun σ => (t σ a).symm))
      faithful := s.forall.2 fun σ h => by
        have := x.compactSpace
        replace h (a) : β σ (S.incl a) = S.incl a := by rw [← t, h]
        have m : σ.1 = 1 := α.faithful _ fun a => i.injective (by simpa [base, x.apply_map] using h (k a))
        simpa [Subgroup.mem_subgroupOf] using x.galois.mem_of_fixes (fun g e => Subtype.ext (inv_eq_one.1 (β.faithful _ e))) (H := q.1.ker.subgroupOf _) (d := (⟨σ, m⟩ : (MonoidHom.fst Flow.line G).ker)⁻¹)
          (isClosed_singleton.preimage (q.continuous.comp continuous_subtype_val)) fun a f => by
            obtain ⟨a, rfl⟩ := S.exists_incl ((mem a).2 fun τ e => by simpa using f (⟨τ, one e⟩ : (MonoidHom.fst Flow.line G).ker)⁻¹ (inv_mem e))
            simpa using h a }
  refine ⟨⟨⟨S.Field, γ, k, Z.toLine.surjective, Z.isCompact_ker, fun {c} => ?_, s.forall.2 fun σ a => S.incl.injective ?_, fun {a} h => ?_⟩, S.incl, base,
    fun σ a => (t σ a).symm⟩, fun a h => S.exists_incl ((mem a).2 h)⟩
  · simp only [← S.incl_mem_consts, x.mem_consts, ← base, S.incl.injective.eq_iff]
  · exact (t ..).trans (by rw [base, base, x.apply_map]; exact congrArg (i <| α · a) (fst σ).symm)
  · exact (x.fixed (a := S.incl a) fun σ e => (t σ a).symm.trans (congrArg _ (h _ ((fst σ).trans e)))).imp fun b e => S.incl.injective ((base b).trans e)

theorem exists_level {S : Set L} (c : S.Countable) : ∃ (Z : Flow) (q : _ →ₜ* Z) (l : Level α β i q), S ⊆ range l.j := by
  obtain ⟨H, _, _, _, _, f, s, h⟩ := OpAction.exists_metrisable (Δ := G)
    ⟨fun g => β (1, g⁻¹), by simp [Prod.mk_one_one], by simp [← β.mul_apply], fun a => (β.continuous a).comp (by fun_prop)⟩ c
  obtain ⟨l, k⟩ := x.exists_fixed (Z := .prod H) (.prodMap (.id _) f) (surjective_id.prodMap s) fun _ => rfl
  refine ⟨_, _, l, fun a m => k a fun ⟨t, g⟩ e => ?_⟩
  obtain rfl : t = 1 := congrArg Prod.fst e
  simpa using h g⁻¹ (by simpa using show f g = 1 from congrArg Prod.snd e) a m

variable [α.Integral] {z : Special L E}

theorem periods_restrict (h : β.periods z ≠ ⊥) : α.periods (x.restrict z) ≠ ⊥ := fun e => h <| eq_bot_iff.2 fun σ m => β.faithful σ fun a => by
  obtain ⟨Z, q, l, sub⟩ := x.exists_level (countable_singleton a)
  obtain ⟨a, rfl⟩ := sub rfl
  obtain ⟨_, _, ⟨C⟩, -⟩ := Integral.out l.X
  suffices l.X.β.periods (l.restrict x z) = ⊥ by rw [l.equivariant, show q σ = 1 from this.le ((l.mem_periods x).2 fun _ => m _), one_apply]
  refine by_contra fun n => ?_
  obtain ⟨o, k⟩ := C.exists_place n
  obtain ⟨τ, m, p⟩ := Cocompact.exists_pos (D := o.D)
  rw [← l.restrict_restrict, ← l.X.out.map_periods, ← k, periods_congr (Special.finite_map ..)] at e
  exact p.ne' (e.le ⟨τ, m, rfl⟩)

theorem exists_const (h : α.periods (x.restrict z) ≠ ⊥) : ∃ y : Special L (Const L), y.finite = z.finite ∧ ∀ c : Const L, y c = c := by
  obtain ⟨y, e⟩ := z.exists_map_eq z.const fun a _ => by
    obtain ⟨Z, q, l, sub⟩ := x.exists_level (countable_singleton a)
    obtain ⟨a, rfl⟩ := sub rfl
    obtain ⟨_, _, ⟨C⟩, -⟩ := Integral.out l.X
    obtain ⟨o, k⟩ := C.exists_place (z := l.restrict x z) fun e => h (by rw [← l.restrict_restrict, ← l.X.out.map_periods, e, Subgroup.map_bot])
    obtain ⟨b, m, f⟩ := l.X.out.mem_consts.1 (o.z a).mem
    exact ⟨.mk (i b) (x.mem_consts.2 ⟨b, m, rfl⟩), by simpa [← f, l.base] using congrArg (· a) k⟩
  exact ⟨y, by rw [← congrArg Special.finite e, Special.finite_map], fun c => z.const.injective (by simpa using congrArg (· c) e)⟩

omit [CompactSpace G] [α.Integral] [IsTopologicalGroup G] in
theorem apply_eq {y : Special L (Const L)} (c : ∀ c : Const L, y c = c) {o : α.Place} (h : ∀ a, i a ∈ y.finite ↔ a ∈ o.z.finite) (a) : y (i a) = i (o.z a) := by
  obtain ⟨j, f⟩ := o.z.exists_map_of_type_eq (z' := y.comp i fun b m => (h b).2 (o.z.finite.const_mem m)) (fun c => ⟨c, o.const c⟩)
    ((Special.type_eq_iff_finite_eq _).2 (CSubring.ext (by simpa)))
  have e (a) : y (i a) = j (o.z a) := by simpa using congrArg (· a) f.symm
  simpa [e] using congrArg Const.val (c (.mk (i (o.z a)) (x.mem_consts.2 ⟨_, Const.mem _, rfl⟩)))

theorem exists_conj {E' : Type} [OpField E'] {z' : Special L E'} {o : α.Place} {t : Flow.line} (h : (x.restrict z).finite = o.z.finite)
    (k : (x.restrict z').finite = (t • o).z.finite) : ∃ g, β.periods z' = β.periods (β.shift g z) := by
  have ne (o : α.Place) : α.periods o.z ≠ ⊥ := fun e => let ⟨σ, m, p⟩ := Cocompact.exists_pos (D := o.D); p.ne' (e.le m)
  obtain ⟨y, e, c⟩ := x.exists_const ((periods_congr h).trans_ne (ne _))
  obtain ⟨y', e', c'⟩ := x.exists_const ((periods_congr k).trans_ne (ne _))
  obtain ⟨g, -, rfl⟩ := x.conjugate_special y y' t fun a => Const.ext <| by
    rw [x.apply_eq c (o := o) (by simp [e, ← h]), x.apply_eq c' (o := t • o) (by simp [e', ← k]), Place.smul_apply]
  exact ⟨g, periods_congr (CSubring.ext (by simp [← e', e]))⟩

end Extends
end QuaternionForms.Translations
