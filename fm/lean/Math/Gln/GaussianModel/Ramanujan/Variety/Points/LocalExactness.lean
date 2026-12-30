import Gln.GaussianModel.Ramanujan.Variety.Points.Support

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P Q : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P] [AddCommGroup Q] [Module X.A Q] {x : X.Point} {S T : Set X.Point} {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P}

theorem Point.mk_eq_zero {m : M} {s : x.ideal.primeCompl} : (.mk m s : x.Stalk M) = 0 ↔ m ∈ x.killed M := by
  simp [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_eq_zero', Submonoid.smul_def, Point.mem_killed, -IsLocalizedModule.mk'_eq_zero]

theorem Point.mk_mem_range {n : N} {s : x.ideal.primeCompl} : (∃ m, x.stalkMap f m = .mk n s) ↔ ∃ a ∉ x.ideal, ∃ m, f m = a • n := by
  constructor
  · rintro ⟨m, h⟩
    induction m using LocalizedModule.induction_on with | h m t
    rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at h
    obtain ⟨u, h⟩ := h
    exact ⟨_, (u * t).2, u • s • m, by simpa [Submonoid.smul_def, mul_smul] using h⟩
  · rintro ⟨a, ha, m, e⟩
    exact ⟨.mk m (⟨a, ha⟩ * s), by rw [LocalizedModule.map_mk, e]; exact LocalizedModule.mk_cancel_common_left ⟨a, ha⟩ s n⟩

theorem Point.forall_stalk {p : x.Stalk M → Prop} : (∀ m, p m) ↔ ∀ m s, p (.mk m s) := ⟨fun h _ _ => h _, LocalizedModule.induction_on⟩

theorem Point.stalkMap_comp (x : X.Point) (f : M →ₗ[X.A] N) (g : N →ₗ[X.A] P) : x.stalkMap (g ∘ₗ f) = x.stalkMap g ∘ₗ x.stalkMap f :=
  LinearMap.ext (x.forall_stalk.2 (by simp))

theorem Point.injective_iff : Injective (x.stalkMap f) ↔ ∀ m, f m = 0 → ∃ a ∉ x.ideal, a • m = 0 := by
  simp only [injective_iff_map_eq_zero, x.forall_stalk, LocalizedModule.map_mk, x.mk_eq_zero, forall_const]
  exact ⟨fun h m e => h m (e ▸ zero_mem _), fun h m ⟨a, ha, e⟩ => x.killed_of_smul ha (h _ (by rwa [map_smul]))⟩

theorem Point.surjective_iff : Surjective (x.stalkMap f) ↔ ∀ n, ∃ a ∉ x.ideal, ∃ m, f m = a • n := by
  simp only [Surjective, x.forall_stalk, x.mk_mem_range, forall_const]

theorem Point.stalkMap_eq_zero : x.stalkMap f = 0 ↔ ∀ m, ∃ a ∉ x.ideal, a • f m = 0 := by
  simp only [LinearMap.ext_iff, x.forall_stalk, LocalizedModule.map_mk, LinearMap.zero_apply, x.mk_eq_zero, forall_const, x.mem_killed]

theorem Point.exact_iff_killed : Exact (x.stalkMap f) (x.stalkMap g) ↔ ∀ n, g n ∈ x.killed P ↔ ∃ a ∉ x.ideal, ∃ m, f m = a • n := by
  simp only [Exact, Set.mem_range, x.forall_stalk, LocalizedModule.map_mk, x.mk_eq_zero, x.mk_mem_range, forall_const]

theorem Point.exact_iff : Exact (x.stalkMap f) (x.stalkMap g) ↔
    (∀ m, ∃ a ∉ x.ideal, a • g (f m) = 0) ∧ ∀ n, g n = 0 → ∃ a ∉ x.ideal, ∃ m, f m = a • n := by
  rw [x.exact_iff_killed]
  refine ⟨fun h => ⟨fun m => (h _).2 ⟨1, x.ideal.one_notMem, m, by simp⟩, fun n e => (h n).1 (e ▸ zero_mem _)⟩, fun ⟨z, h⟩ n => ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, e⟩
    obtain ⟨b, hb, m, e⟩ := h (a • n) (by rwa [map_smul])
    exact ⟨b * a, x.isPrime.mul_notMem hb ha, m, by rwa [mul_smul]⟩
  · exact fun ⟨a, ha, m, e⟩ => x.killed_of_smul ha (by rw [← map_smul, ← e]; exact z m)

theorem injOn_iff : X.InjOn S f ↔ ∀ x ∈ S, ∀ m, f m = 0 → ∃ a ∉ x.ideal, a • m = 0 := forall₂_congr fun _ _ => Point.injective_iff
theorem surjOn_iff : X.SurjOn S f ↔ ∀ x ∈ S, ∀ n, ∃ a ∉ x.ideal, ∃ m, f m = a • n := forall₂_congr fun _ _ => Point.surjective_iff
theorem isoOn_iff : X.IsoOn S f ↔ X.InjOn S f ∧ X.SurjOn S f := forall₂_and

theorem exactOn_iff (h : ∀ m, g (f m) = 0) : X.ExactOn S f g ↔ ∀ x ∈ S, ∀ n, g n = 0 → ∃ a ∉ x.ideal, ∃ m, f m = a • n :=
  forall₂_congr fun x _ => x.exact_iff.trans (and_iff_right fun m => ⟨1, x.ideal.one_notMem, by simp [h]⟩)

theorem notMem_supp_sub {K : Submodule X.A M} : x ∉ X.supp K ↔ ∀ m ∈ K, ∃ a ∉ x.ideal, a • m = 0 := by simp [notMem_supp]

theorem notMem_supp_quot {K : Submodule X.A M} : x ∉ X.supp (M ⧸ K) ↔ ∀ m : M, ∃ a ∉ x.ideal, a • m ∈ K := by
  simp only [notMem_supp, (Submodule.Quotient.mk_surjective K).forall, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

theorem injOn_iff_disjoint : X.InjOn S f ↔ Disjoint S (X.supp f.ker) := by simp only [injOn_iff, Set.disjoint_left, notMem_supp_sub, LinearMap.mem_ker]

theorem surjOn_iff_disjoint : X.SurjOn S f ↔ Disjoint S (X.supp (N ⧸ f.range)) := by
  simp only [surjOn_iff, Set.disjoint_left, notMem_supp_quot, LinearMap.mem_range]

theorem exactOn_iff_disjoint (h : ∀ m, g (f m) = 0) : X.ExactOn S f g ↔ Disjoint S (X.supp (g.ker ⧸ f.range.comap g.ker.subtype)) := by
  simp [exactOn_iff h, Set.disjoint_left, notMem_supp_quot]

namespace InjOn
theorem mono (h : X.InjOn S f) (l : T ⊆ S) : X.InjOn T f := fun x hx => h x (l hx)
theorem of_null (h : f.ker ≤ X.torsion M) : X.InjOn S f := injOn_iff.2 fun x _ _ e => x.torsion_le_killed (h e)
theorem of_injective (h : Injective f) : X.InjOn S f := fun _ _ => LocalizedModule.map_injective _ _ h
theorem comp (hg : X.InjOn S g) (hf : X.InjOn S f) : X.InjOn S (g ∘ₗ f) := fun x h => x.stalkMap_comp f g ▸ (hg x h).comp (hf x h)
theorem of_comp (h : X.InjOn S (g ∘ₗ f)) : X.InjOn S f := fun x m => .of_comp (f := x.stalkMap g) (by simpa [x.stalkMap_comp] using h x m)

theorem of_comp_right (h : X.InjOn S (g ∘ₗ f)) (hf : X.SurjOn S f) : X.InjOn S g :=
  fun x m => .of_comp_right (by simpa [x.stalkMap_comp] using h x m) (hf x m)

theorem generise (h : X.InjOn S f) (l : ∀ x ∈ T, ∃ y ∈ S, x ≤ y) : X.InjOn T f :=
  injOn_iff.2 fun x hx m e => (l x hx).elim fun y hy => (injOn_iff.1 h y hy.1 m e).imp fun _ => .imp_left (mt (hy.2 ·))

theorem supp (h : X.InjOn S f) : S ∩ X.supp M ⊆ X.supp N :=
  fun x m => by_contra fun n => have := notMem_supp_iff_stalk.1 n; notMem_supp_iff_stalk.2 (h x m.1).subsingleton m.2

end InjOn

namespace SurjOn
theorem mono (h : X.SurjOn S f) (l : T ⊆ S) : X.SurjOn T f := fun x hx => h x (l hx)
theorem of_null (h : X.Null (N ⧸ f.range)) : X.SurjOn S f := by simp [surjOn_iff_disjoint, h.supp_eq]
theorem of_surjective (h : Surjective f) : X.SurjOn S f := fun _ _ => LocalizedModule.map_surjective _ _ h
theorem comp (hg : X.SurjOn S g) (hf : X.SurjOn S f) : X.SurjOn S (g ∘ₗ f) := fun x h => x.stalkMap_comp f g ▸ (hg x h).comp (hf x h)
theorem of_comp (h : X.SurjOn S (g ∘ₗ f)) : X.SurjOn S g := fun x m => .of_comp (g := x.stalkMap f) (by simpa [x.stalkMap_comp] using h x m)

theorem of_comp_left (h : X.SurjOn S (g ∘ₗ f)) (hg : X.InjOn S g) : X.SurjOn S f :=
  fun x m => .of_comp_left (by simpa [x.stalkMap_comp] using h x m) (hg x m)

theorem generise (h : X.SurjOn S f) (l : ∀ x ∈ T, ∃ y ∈ S, x ≤ y) : X.SurjOn T f :=
  surjOn_iff.2 fun x hx m => (l x hx).elim fun y hy => (surjOn_iff.1 h y hy.1 m).imp fun _ => .imp_left (mt (hy.2 ·))

theorem supp (h : X.SurjOn S f) : S ∩ X.supp N ⊆ X.supp M :=
  fun x m => by_contra fun n => have := notMem_supp_iff_stalk.1 n; notMem_supp_iff_stalk.2 (h x m.1).subsingleton m.2

end SurjOn

namespace IsoOn
theorem inj (h : X.IsoOn S f) : X.InjOn S f := (isoOn_iff.1 h).1
theorem surj (h : X.IsoOn S f) : X.SurjOn S f := (isoOn_iff.1 h).2
theorem mk (h : X.InjOn S f) (h' : X.SurjOn S f) : X.IsoOn S f := isoOn_iff.2 ⟨h, h'⟩
theorem mono (h : X.IsoOn S f) (l : T ⊆ S) : X.IsoOn T f := fun x hx => h x (l hx)
theorem of_bijective (h : Bijective f) : X.IsoOn S f := .mk (.of_injective h.1) (.of_surjective h.2)
theorem comp (hg : X.IsoOn S g) (hf : X.IsoOn S f) : X.IsoOn S (g ∘ₗ f) := .mk (hg.inj.comp hf.inj) (hg.surj.comp hf.surj)
theorem of_comp_left (h : X.IsoOn S (g ∘ₗ f)) (hg : X.InjOn S g) : X.IsoOn S f := .mk h.inj.of_comp (h.surj.of_comp_left hg)
theorem of_comp_right (h : X.IsoOn S (g ∘ₗ f)) (hf : X.SurjOn S f) : X.IsoOn S g := .mk (h.inj.of_comp_right hf) h.surj.of_comp
theorem generise (h : X.IsoOn S f) (l : ∀ x ∈ T, ∃ y ∈ S, x ≤ y) : X.IsoOn T f := .mk (h.inj.generise l) (h.surj.generise l)

theorem supp (h : X.IsoOn S f) : S ∩ X.supp M = S ∩ X.supp N :=
  (Set.subset_inter Set.inter_subset_left h.inj.supp).antisymm (Set.subset_inter Set.inter_subset_left h.surj.supp)

theorem supp_eq (h : X.IsoOn .univ f) : X.supp M = X.supp N := by simpa using h.supp
end IsoOn

theorem isoOn_subtype {K : Submodule X.A M} : X.IsoOn S K.subtype ↔ Disjoint S (X.supp (M ⧸ K)) := by
  rw [isoOn_iff, and_iff_right (.of_injective K.injective_subtype), surjOn_iff_disjoint, K.range_subtype]

theorem isoOn_mkQ {K : Submodule X.A M} : X.IsoOn S K.mkQ ↔ Disjoint S (X.supp K) := by
  rw [isoOn_iff, and_iff_left (.of_surjective K.mkQ_surjective), injOn_iff_disjoint, K.ker_mkQ]

namespace ExactOn
theorem mono (h : X.ExactOn S f g) (l : T ⊆ S) : X.ExactOn T f g := fun x hx => h x (l hx)
theorem of_exact (h : Exact f g) : X.ExactOn S f g := fun _ _ => LocalizedModule.map_exact _ _ _ h

theorem generise (h : X.ExactOn S f g) (l : ∀ x ∈ T, ∃ y ∈ S, x ≤ y) : X.ExactOn T f g := fun x hx => by
  obtain ⟨y, hy, l⟩ := l x hx
  obtain ⟨a, b⟩ := y.exact_iff.1 (h y hy)
  exact x.exact_iff.2 ⟨fun m => (a m).imp fun _ => .imp_left (mt (l ·)), fun n e => (b n e).imp fun _ => .imp_left (mt (l ·))⟩

theorem supp (h : X.ExactOn S f g) : S ∩ X.supp N ⊆ X.supp M ∪ X.supp P := fun x m => by
  by_contra n
  obtain ⟨_, _⟩ := (not_or.1 n).imp notMem_supp_iff_stalk.1 notMem_supp_iff_stalk.1
  refine notMem_supp_iff_stalk.2 (subsingleton_of_forall_eq 0 fun n => ?_) m.2
  obtain ⟨m, rfl⟩ := (h x m.1 n).1 (Subsingleton.elim ..)
  rw [Subsingleton.elim m 0, map_zero]

theorem inj (h : X.ExactOn S f g) (d : Disjoint S (X.supp M)) : X.InjOn S g := fun x m => by
  have := notMem_supp_iff_stalk.1 (Set.disjoint_left.1 d m)
  rw [← LinearMap.ker_eq_bot, (h x m).linearMap_ker_eq, Subsingleton.elim (x.stalkMap f) 0, LinearMap.range_zero]

theorem surj (h : X.ExactOn S f g) (d : Disjoint S (X.supp P)) : X.SurjOn S f := fun x m n =>
  have := notMem_supp_iff_stalk.1 (Set.disjoint_left.1 d m)
  (h x m n).1 (Subsingleton.elim ..)

end ExactOn

theorem SurjOn.exactOn_comp {e : Q →ₗ[X.A] M} (he : X.SurjOn S e) : X.ExactOn S (f ∘ₗ e) g ↔ X.ExactOn S f g :=
  forall₂_congr fun x m => by rw [x.stalkMap_comp]; exact (he x m).comp_exact_iff_exact

theorem InjOn.exactOn_comp {e : P →ₗ[X.A] Q} (he : X.InjOn S e) : X.ExactOn S f (e ∘ₗ g) ↔ X.ExactOn S f g :=
  forall₂_congr fun x m => by rw [x.stalkMap_comp]; exact (he x m).comp_exact_iff_exact

theorem IsoOn.exactOn_comp {e : P →ₗ[X.A] Q} (hg : X.IsoOn S g) : X.ExactOn S (g ∘ₗ f) e ↔ X.ExactOn S f (e ∘ₗ g) :=
  forall₂_congr fun x m => by simp only [x.stalkMap_comp, Exact, (hg x m).2.forall, Set.mem_range, LinearMap.comp_apply, (hg x m).1.eq_iff]

theorem exactOn_iff_surjOn (h : ∀ m, g (f m) = 0) : X.ExactOn S f g ↔ X.SurjOn S (f.codRestrict g.ker h) := by
  simp [exactOn_iff h, surjOn_iff, Subtype.ext_iff, LinearMap.codRestrict]

theorem exactOn_iff_injOn (h : f.range ≤ g.ker) : X.ExactOn S f g ↔ X.InjOn S (f.range.liftQ g h) := by
  simp only [exactOn_iff fun m => h ⟨m, rfl⟩, injOn_iff, (Submodule.Quotient.mk_surjective _).forall, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, Submodule.liftQ_apply, LinearMap.mem_range]

end RamanujanBound.Variety
