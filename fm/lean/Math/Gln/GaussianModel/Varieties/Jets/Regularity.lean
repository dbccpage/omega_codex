import Gln.GaussianModel.Varieties.Jets.Defs
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties
open RamanujanBound RamanujanBound.Variety Finset Function MvPolynomial

theorem Jets.steps {τ : Type} [Finite τ] [DecidableEq τ] {p : (τ → ℕ) → Prop} (zero : p 0) (succ : ∀ s i, p s → p (s + Pi.single i 1)) (s) : p s := by
  have this (t) : ∀ s, p s → p (s + t) := Pi.single_induction (fun t => ∀ s, p s → p (s + t)) t (fun _ => id) (fun _ _ a b s h => add_assoc s .. ▸ b _ (a _ h))
    fun i n s h => by induction n <;> simp [Pi.single_add, ← add_assoc, *]
  simpa using this s 0 zero

theorem Jets.artinRees {A M τ : Type} [CommRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M] [Fintype τ] [DecidableEq τ]
    (J : τ → Ideal A) (Z : Submodule A M) : ∃ F : Finset (τ → ℕ), ∀ Q : (τ → ℕ) → Submodule A M, (∀ s p, J p • Q s ≤ Q (s + Pi.single p 1)) →
      (∀ s ∈ F, Z ⊓ (∏ p, J p ^ s p) • ⊤ ≤ Q s) → ∀ s, Z ⊓ (∏ p, J p ^ s p) • ⊤ ≤ Q s := by
  classical
  choose n g hg using fun p => Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (J p))
  obtain ⟨r, π, onto⟩ := Module.Finite.exists_fin' A M
  let B := MvPolynomial (Σ p, Fin (n p)) A
  let ev : B →ₐ[A] MvPolynomial τ A := aeval fun i => g i.1 i.2 • X i.1
  let val (s : τ → ℕ) : (Fin r → B) →ₗ[A] M := π ∘ₗ (lcoeff A (Finsupp.equivFunOnFinite.symm s) ∘ₗ ev.toLinearMap).compLeft _
  have up (s i ξ) : val (s + Pi.single i.1 1) ((X i : B) • ξ) = g i.1 i.2 • val s ξ := by
    refine .trans (congrArg π (funext fun l => ?_)) (π.map_smul ..)
    have : Finsupp.equivFunOnFinite.symm (s + Pi.single i.1 1) = .single i.1 1 + Finsupp.equivFunOnFinite.symm s := by
      ext; simp [add_comm, Finsupp.single_eq_pi_single]
    simp [this, ev, B]
  have cases (s) (i : Σ p, Fin (n p)) : (∃ t, s = t + Pi.single i.1 1) ∨ s i.1 = 0 ∧ ∀ ξ, val s ((X i : B) • ξ) = 0 := by
    by_cases h : s i.1 = 0
    · exact .inr ⟨h, fun ξ => .trans (congrArg π (funext fun l => by simp [ev, B, coeff_X_mul', h])) π.map_zero⟩
    · exact .inl ⟨s - Pi.single i.1 1, funext fun p => by by_cases k : p = i.1 <;> simp [k]; omega⟩
  have lift (s : τ → ℕ) : ∀ m ∈ (∏ p, J p ^ s p) • (⊤ : Submodule A M), LinearMap.single A (fun _ => M) s m ∈ (LinearMap.pi val).range := by
    induction s using steps with
    | zero =>
      refine onto.forall.2 fun v _ => ⟨fun l => C (v l), funext fun s => ?_⟩
      have : 0 = Finsupp.equivFunOnFinite.symm s ↔ s = 0 := by rw [eq_comm, Equiv.symm_apply_eq]; rfl
      change π (fun l => (ev (C (v l))).coeff _) = _
      simp only [ev, B, aeval_C, algebraMap_eq, coeff_C, this]
      by_cases h : s = 0 <;> simp [h, ← Pi.zero_def]
    | succ s p ih =>
      have : ∏ q, J q ^ (s + Pi.single p 1 : τ → ℕ) q = J p * ∏ q, J q ^ s q := by simp [pow_add, prod_mul_distrib, Pi.single_apply, -Ideal.one_eq_top, -mul_ite, mul_comm]
      rw [this, mul_smul, ← hg p]
      refine (Submodule.smul_le (P := (LinearMap.pi val).range.comap _)).2 fun a ha m hm => ?_
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 ha
      obtain ⟨ξ, e⟩ := ih m hm
      rw [sum_smul]
      refine sum_mem fun i _ => smul_assoc (c i) (g p i) m ▸ Submodule.smul_mem _ _ ⟨(X ⟨p, i⟩ : B) • ξ, funext fun t => ?_⟩
      obtain ⟨t, rfl⟩ | ⟨z, h⟩ := cases t ⟨p, i⟩
      · refine (up t ⟨p, i⟩ ξ).trans ((congrArg _ (congrFun e t)).trans ?_)
        by_cases h : t = s <;> simp [h]
      · exact (h ξ).trans (Pi.single_eq_of_ne (M := fun _ => M) (show t ≠ s + Pi.single p 1 by rintro rfl; simp at z) _).symm
  choose ξ hξ using fun x : Σ s : τ → ℕ, ↥(Z ⊓ (∏ p, J p ^ s p) • ⊤) => lift x.1 x.2 x.2.2.2
  obtain ⟨F, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Submodule.span B (.range ξ)))
  obtain ⟨F, -, rfl⟩ := subset_set_image_iff.1 (sub.trans Set.image_univ.ge)
  refine ⟨F.image (·.1), fun Q step base s m hm => ?_⟩
  suffices ∀ t, val t (ξ ⟨s, m, hm⟩) ∈ Q t by simpa using Set.mem_of_eq_of_mem (congrFun (hξ ⟨s, m, hm⟩) s).symm (this s)
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ a b t => by simpa using add_mem (a t) (b t)) (fun b x _ => ?_)
    (span.le (Submodule.subset_span ⟨⟨s, m, hm⟩, rfl⟩))
  · refine forall_mem_image.2 fun x h t => Set.mem_of_eq_of_mem (congrFun (hξ x) t) ?_
    by_cases k : t = x.1 <;> simp [k, base _ (mem_image_of_mem _ h) x.2.2]
  · intro h
    induction b using MvPolynomial.induction_on with
    | C a => exact fun t => by rw [← algebraMap_eq, algebraMap_smul, map_smul]; exact Submodule.smul_mem _ _ (h t)
    | add _ _ a b => exact fun t => by simpa [add_smul] using add_mem (a t) (b t)
    | mul_X b i ih =>
      intro t
      rw [mul_comm, mul_smul]
      obtain ⟨t, rfl⟩ | ⟨-, z⟩ := cases t i
      · exact up .. ▸ step _ _ (Submodule.smul_mem_smul ((hg _).le (Submodule.subset_span ⟨_, rfl⟩)) (ih t))
      · exact z _ ▸ zero_mem _

namespace Embedded
variable {k : Type} [CommRing k] {X Y : Variety k} {S T : Blocks} (e : Embedded X S) {u v : S.ι → ℕ} {E F H : X.Mod} {g h : X.G}

def unitHom : (S.ι → ℕ) →+ X.G := e.degree.toAddMonoidHom.comp ((Nat.castAddMonoidHom ℤ).compLeft _)

theorem unit_plus (v w) : e.unit (v + w) = e.unit v + e.unit w := e.unitHom.map_add v w

theorem unit_times (c : ℕ) (v) : e.unit (c • v) = c • e.unit v := e.unitHom.map_nsmul c v

@[simp] theorem unit_nought : e.unit 0 = 0 := e.unitHom.map_zero

theorem unit_single (i) : e.unit (Pi.single i 1) = (e.system i).deg := congrArg e.degree (by ext; simp [Pi.single_apply])

theorem exists_add_unit (g) : ∃ v w, g + e.unit v = e.unit w := by
  obtain ⟨g, rfl⟩ := e.degree.surjective g
  exact ⟨fun i => (-g i).toNat, fun i => (g i).toNat, (map_add ..).symm.trans (congrArg e.degree (funext fun i => by simp only [Pi.add_apply]; omega))⟩

theorem exists_notMem (x : X.Point) (g h) : ∃ v, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.deg + g = h + e.unit v := by
  obtain ⟨w, v, q⟩ := e.exists_add_unit (g - h)
  obtain ⟨a, m, n⟩ := e.generated (g := fun i => w i) (by simp) x
  exact ⟨v, ⟨e.unit w, a, m⟩, n, by rw [← q]; abel⟩

theorem form_induction {C : X.G → X.A → Prop} (one : ∀ c, C 0 (algebraMap k _ c)) (zero : ∀ g, C g 0) (add : ∀ g a b, C g a → C g b → C g (a + b))
    (mul : ∀ g i j, ∀ a ∈ X.deg g, C g a → C (g + (e.system i).deg) (a * (e.system i).val j)) {a} (m : a ∈ X.deg g) : C g a := by
  suffices ∀ a g, C g (X.O.proj g a) from X.O.proj_of_mem m ▸ this a g
  refine e.surjective.forall.2 fun f => ?_
  induction f using MvPolynomial.induction_on with intro g
  | C c => rw [algHom_C, X.O.proj_eq_ite (SetLike.algebraMap_mem_graded X.deg c)]; split; exacts [‹0 = g› ▸ one c, zero g]
  | add _ _ a b => simpa only [map_add] using add _ _ _ (a g) (b g)
  | mul_X f i h =>
    convert mul _ i.1 i.2 _ (X.O.proj_mem ..) (h (g - (e.system i.1).deg)) using 1
    · simp
    · rw [map_mul, mul_comm]; exact (X.O.proj_smul ((e.system i.1).mem i.2) ..).trans (mul_comm ..)

theorem exists_unit_of_mem {a} (m : a ∈ X.deg g) : a = 0 ∨ ∃ v, g = e.unit v :=
  e.form_induction (C := fun g a => a = 0 ∨ ∃ v, g = e.unit v) (fun _ => .inr ⟨0, by simp⟩) (by simp) (by grind)
    (fun _ i _ _ _ => Or.imp (by simp +contextual) fun ⟨v, h⟩ => ⟨v + Pi.single i 1, by rw [h, unit_plus, unit_single]⟩) m

theorem mem_span_system {a} (m : a ∈ X.deg (e.unit v)) {i} (p : v i ≠ 0) : a ∈ Ideal.span (.range (e.system i).val) := by
  refine e.form_induction (C := fun g a => e.degree.symm g i ≠ 0 → a ∈ Ideal.span (.range (e.system i).val)) (by simp) (by simp)
    (fun _ _ _ a b h => add_mem (a h) (b h)) (fun g l j a _ h n => ?_) m (by simpa [unit])
  obtain rfl | k := eq_or_ne l i
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · exact Ideal.mul_mem_right _ _ (h (by simpa [system, k] using n))

section
variable {e}

theorem GoodFrom.good (r : e.GoodFrom E g) (v) (q : g + e.unit v = h) : E.Good h := q ▸ r v

theorem GoodFrom.add (r : e.GoodFrom E g) (v) (q : g + e.unit v = h) : e.GoodFrom E h := fun w => r.good (v + w) (by rw [unit_plus, ← q, add_assoc])

theorem GoodFrom.mono (r : e.GoodFrom E (e.unit u)) (l : u ≤ v) : e.GoodFrom E (e.unit v) :=
  r.add (v - u) (by rw [← unit_plus, add_tsub_cancel_of_le l])

theorem goodFrom_twist : e.GoodFrom (E.twist h) g ↔ e.GoodFrom E (g + h) := by simp only [GoodFrom, Mod.good_twist, add_right_comm]

end

theorem goodFrom_of_koszul (h : ∀ v i p, E.KoszulExact (e.system i).form p (g + e.unit v)) : e.GoodFrom E g := fun v =>
  Mod.good_of_koszulExact (fun i => (e.system i).form) (fun i => (e.system i).irr_le)
    (fun j => Ideal.le_radical (e.irr_eq ▸ Ideal.prod_mem_prod fun i _ => Ideal.subset_span ⟨j i, rfl⟩)) (R := .range (g + e.unit ·))
    (Set.forall_mem_range.2 fun v i _ => ⟨v + Pi.single i 1, by simp [unit_plus, unit_single, add_assoc]⟩) (Set.forall_mem_range.2 h) ⟨v, rfl⟩

theorem goodFrom_push {e' : Embedded Y T} {N : Y.Mod} (f : Map Y X) (hf : ∀ v, ∃ w, f.deg (e.unit v) = e'.unit w) (r : e'.GoodFrom N (f.deg g)) :
    e.GoodFrom (f.push N) g := e.goodFrom_of_koszul fun v i p c hc z => by
  let s j := f.form ((e.system i).form j)
  let d (T : Finset (S.factor i).Var) := g + e.unit v + ∑ j ∈ T, ((e.system i).form j).deg
  have K (c T) : f.fromPush N (Koszul.d (fun j => ((e.system i).form j).val) c T) = Koszul.d (fun j => (s j).val) (fun U => f.fromPush N (c U)) T := by
    simp only [Koszul.d_apply, map_sum, map_zsmul, LinearMap.map_smulₛₗ]; rfl
  obtain ⟨b, q⟩ := Mod.koszulExact_of_good (M := N) (s := s) (p := p) (g := f.deg (g + e.unit v))
    (f.irr_le.trans <| Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono (e.system i).irr_le).trans <| (Ideal.map_radical_le _).trans_eq <| by
      rw [Ideal.map_span, ← Set.range_comp]; rfl)
    (fun T _ => have ⟨w, q⟩ := hf (v + #T • Pi.single i 1); r.good w (by simp only [← q, unit_plus, unit_times, unit_single]; simp [s, add_assoc]))
    (fun U => f.fromPush N (c U)) ⟨fun T => by simpa [s] using f.fromPush_mem (hc.mem T), fun T n => by rw [hc.zero T n, map_zero]⟩
    (funext fun T => by rw [← K, z]; exact map_zero _)
  have D {T j} (m : j ∈ T) : (e.system i).deg + d (T.erase j) = d T := by simp only [d, ← add_sum_erase _ _ m]; exact add_left_comm ..
  refine ⟨fun T => f.toPush N (d T) ⟨_, N.proj_mem _ (b T)⟩, funext fun T => f.push_eq
    (Submodule.sum_mem _ fun j m => zsmul_mem (Mod.smul_mem' _ ((e.system i).mem j) (f.toPush_mem ..) (D m)) _) (hc.mem T) ?_⟩
  rw [K, ← N.proj_of_mem (f.fromPush_mem (hc.mem T)), ← congrFun q T, Koszul.d_apply, Koszul.d_apply, map_sum]
  refine sum_congr rfl fun j m => ?_
  rw [map_zsmul, f.fromPush_toPush, ← N.proj_add_smul (s j).mem]
  exact congr(_ • N.proj $((f.deg.map_add ..).symm.trans (congrArg f.deg (D m))) _)

def Low (E : X.Mod) (P : Submodule X.A E) (g : X.G) : Prop := P ≤ .span X.A {m | m ∈ P ∧ ∃ v, m ∈ E.deg (g - e.unit v)}

theorem eventually_low (P : Submodule X.A E) [E.Homog P] (fg : P.FG) (g) : ∀ᶠ c in Filter.atTop, e.Low E P (e.unit c + g) := by
  obtain ⟨s, q⟩ := fg
  have this (h) : ∀ᶠ c in Filter.atTop, ∃ v, h = e.unit c + g - e.unit v := by
    obtain ⟨v, w, q⟩ := e.exists_add_unit (h - g)
    filter_upwards [Filter.eventually_ge_atTop w] with c l
    obtain ⟨c, rfl⟩ := exists_add_of_le l
    exact ⟨v + c, by rw [unit_plus, unit_plus, ← q]; abel⟩
  filter_upwards [(s.biUnion E.degrees).eventually_all.2 fun h _ => this h] with c l
  refine q.ge.trans (Submodule.span_le.2 fun m hm => E.sum_proj m ▸ sum_mem fun h d => Submodule.subset_span ?_)
  exact ⟨E.proj_mem_of_mem (q.le (Submodule.subset_span hm)) _, (l h (mem_biUnion.2 ⟨m, hm, d⟩)).imp fun _ q => E.mem_of_eq (E.proj_mem ..) q⟩

variable [IsNoetherianRing k]

theorem _root_.GaussianVarieties.Jets.exists_goodFrom_prod [e : Embedded X S] {τ : Type} [Fintype τ] (E : X.Mod) [Module.Finite X.A E] (J : τ → Ideal X.A) (w : τ → X.G)
    (h : ∀ p, J p ≤ .span {f | f ∈ J p ∧ ∃ v, f ∈ X.deg (w p - e.unit v)}) :
    ∃ g, ∀ (s : τ → ℕ) (P : Submodule X.A E) [E.Homog P], P = (∏ p, J p ^ s p) • ⊤ → e.GoodFrom (E.sub P) (e.unit g + ∑ p, s p • w p) := by
  classical
  have hJ (p) : X.Homog (J p) := (h p).antisymm (Ideal.span_le.2 fun _ m => m.1) ▸ homog_span _ fun _ ⟨_, _, m⟩ => ⟨_, m⟩
  have (s : τ → ℕ) : X.Homog (∏ p, J p ^ s p) :=
    prod_induction _ X.Homog (fun _ _ _ _ => inferInstance) (by rw [Ideal.one_eq_top]; infer_instance) fun _ _ => inferInstance
  let M (i) : X.Mod := .pi fun T : Finset (S.factor i).Var => E.twist (∑ _ ∈ T, (e.system i).deg)
  let d (i) : M i ⟶ M i := ⟨Koszul.d (e.system i).val, fun m => Mod.mem_pi.2 fun T => Submodule.sum_mem _ fun j l =>
    zsmul_mem (E.smul_mem' ((e.system i).mem j) (Mod.mem_pi.1 m _) (by rw [← add_sum_erase _ _ l]; exact add_left_comm ..)) _⟩
  have low (i) : ∀ᶠ c in Filter.atTop, ∀ s : τ → ℕ, e.Low (M i) ((d i).hom.ker ⊓ (∏ p, J p ^ s p) • ⊤) (e.unit c + ∑ p, s p • w p) := by
    have : Module.Finite X.A (M i) := inferInstanceAs (Module.Finite X.A (_ → E))
    obtain ⟨F, ar⟩ := Jets.artinRees J (d i).hom.ker
    filter_upwards [F.eventually_all.2 fun s _ => e.eventually_low ((d i).hom.ker ⊓ (∏ p, J p ^ s p) • ⊤) (IsNoetherian.noetherian _) (∑ p, s p • w p)] with c l
    refine ar _ (fun s p => (Submodule.smul_mono_left (h p)).trans ?_) l
    rw [Submodule.span_smul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, ⟨a, v, hf⟩, m, ⟨⟨z, b⟩, v', hm⟩, rfl⟩
    refine ⟨⟨Submodule.smul_mem _ _ z, ?_⟩, v + v', (M i).smul_mem' hf hm (by simp [unit_plus, add_smul, sum_add_distrib, Pi.single_apply]; abel)⟩
    have : ∏ q, J q ^ (s + Pi.single p 1 : τ → ℕ) q = J p * ∏ q, J q ^ s q := by simp [pow_add, prod_mul_distrib, Pi.single_apply, -Ideal.one_eq_top, -mul_ite, mul_comm]
    rw [this, mul_smul]
    exact Submodule.smul_mem_smul a b
  obtain ⟨c, low⟩ := (Filter.eventually_all.2 low).exists
  refine ⟨c + 1, fun s P _ hP => e.goodFrom_of_koszul fun v i p z hz dz => ?_⟩
  have mem (m : M i) : m ∈ (∏ p, J p ^ s p) • (⊤ : Submodule X.A (M i)) ↔ ∀ T, m T ∈ P := hP ▸
    ⟨fun h T => Submodule.smul_top_le_comap_smul_top _ (LinearMap.proj (φ := fun _ => E) T) h, fun h => univ_sum_single m ▸
      sum_mem fun T _ => Submodule.smul_top_le_comap_smul_top _ (LinearMap.single X.A (fun _ => E) T) (h T)⟩
  have K := Koszul.d_comp (e.system i).val P.subtype
  let m : M i := P.subtype ∘ z
  let B : Submodule X.A (M i) := (Koszul.d (e.system i).val).range.map (P.subtype.compLeft _)
  suffices ∀ a : X.A, (M i).proj (e.unit (c + 1) + ∑ p, s p • w p + e.unit v) (a • m) ∈ B by
    have := this 1
    rw [one_smul, (M i).proj_of_mem (m := m) (Mod.mem_pi.2 hz.mem)] at this
    obtain ⟨_, ⟨b, rfl⟩, q⟩ := this
    exact ⟨b, funext fun T => Subtype.ext (congrFun q T)⟩
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ x y a => by simpa using add_mem (x a) (y a)) (fun b _ _ x a => by simpa [mul_smul] using x (a * b))
    (low i s (x := m) ⟨(K z).trans (congrArg (P.subtype ∘ ·) dz), (mem m).2 fun T => (z T).2⟩)
  rintro n ⟨⟨dn, hn⟩, v', deg⟩ a
  rw [(M i).proj_smul_right deg]
  exact ⟨_, Koszul.exists_d_eq_smul _ (c := fun T => (⟨n T, (mem n).1 hn T⟩ : P)) (e.mem_span_system (v := 1 + v + v')
    (X.O.mem_of_eq (X.O.proj_mem ..) (by simp only [unit_plus]; abel)) (by simp)) (funext fun T => Subtype.ext (congrFun ((K fun T => ⟨n T, (mem n).1 hn T⟩).symm.trans dn) T)), rfl⟩

theorem exists_goodFrom (E : X.Mod) [Module.Finite X.A E] : ∃ c, e.GoodFrom E (e.unit c) :=
  (Jets.exists_goodFrom_prod (e := e) E (τ := Empty) nofun nofun nofun).imp fun _ h v =>
    (Mod.good_congr (E.incl ⊤) Submodule.topEquiv.bijective).1 (by simpa using h 0 ⊤ (by simp) v)

theorem _root_.GaussianVarieties.Jets.eventually_le (c : S.ι → ℕ) : ∀ᶠ a : ℕ in .atTop, ∀ u : S.ι → ℕ, (∀ i, 0 < u i) → c ≤ a • u := by
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop (c i)] with a l u p i using (l i).trans (Nat.le_mul_of_pos_right _ (p i))

variable (X) in
theorem _root_.GaussianVarieties.Jets.eventually_goodFrom [e : Embedded X S] (E : X.Mod) [Module.Finite X.A E] :
    ∀ᶠ a : ℕ in .atTop, ∀ u : S.ι → ℕ, (∀ i, 0 < u i) → e.GoodFrom E (a • e.unit u) :=
  have ⟨c, h⟩ := e.exists_goodFrom E
  (Jets.eventually_le c).mono fun a l u p => e.unit_times a u ▸ h.mono (l u p)

end Embedded
end GaussianVarieties
