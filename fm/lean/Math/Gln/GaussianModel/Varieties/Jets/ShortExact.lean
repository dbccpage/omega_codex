import Gln.GaussianModel.Varieties.Jets.Regularity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties
open RamanujanBound RamanujanBound.Variety Finset Function CategoryTheory

variable {k : Type} [CommRing k] {X Y : Variety k} {S T : Blocks} {E F H : X.Mod} {g h : X.G}

theorem Jets.exists_good_of_resolved (X : Variety k) : ∃ r, ∀ (C : ℕ → X.Mod → Prop) (g), (∀ n E, C (n + 1) E → ∃ (K F : X.Mod) (i : K ⟶ F) (π : F ⟶ E),
    C n K ∧ F.Good g ∧ X.ShortExact i.hom π.hom ∧ (∀ m, π (i m) = 0) ∧ ∀ m ∈ E.deg g, ∃ f, π f = m) → ∀ E, C r E → E.Good g := by
  obtain ⟨r, van⟩ := X.exists_H_eq_zero
  refine ⟨r + 2, fun C g step E c => ?_⟩
  have high (n) : ∀ E i, C n E → r ≤ i + n → (E.H (i + 1)).deg g = ⊥ := by
    induction n with intro E i c l
    | zero => exact (Submodule.eq_bot_iff _).2 fun _ _ => van _ _ (by omega) _
    | succ n ih =>
      obtain ⟨K, F, _, _, c, good, s, -⟩ := step n E c
      exact s.bot₃ (good.higher i) (ih K _ c (by omega))
  have onto (n E) (c : C (n + 1) E) (l : r ≤ n) : ∀ c ∈ (E.H 0).deg g, ∃ m, X.toH E m = c := fun b m => by
    obtain ⟨K, F, _, π, c, good, s, -⟩ := step n E c
    obtain ⟨b, m', rfl⟩ := s.exists₃ m ((high n K 0 c (by omega)).le (s.δ_mem m))
    obtain ⟨f, -, rfl⟩ := good.exists m'
    exact ⟨π f, by simp⟩
  refine .of (fun m hm t => ?_) (onto _ E c (by omega)) fun i => high _ E i c (by omega)
  obtain ⟨K, F, i, π, c, good, s, z, surj⟩ := step _ E c
  obtain ⟨f, hf, rfl⟩ := Mod.exists_preimage π hm (surj m hm)
  obtain ⟨b, hb, q⟩ := s.exists₂ (F.toH.map_mem hf) (by simpa [toH_eq_zero] using t)
  obtain ⟨n, hn, rfl⟩ := Mod.exists_preimage K.toH hb (onto _ K c le_rfl b hb)
  rw [← good.bijOn.injOn (i.map_mem hn) hf (by simpa using q), z]

namespace Embedded
variable (e : Embedded X S) {e' : Embedded Y T}

def cone : AddSubmonoid X.G := AddMonoidHom.mrange e.unitHom

theorem mem_cone : g ∈ e.cone ↔ ∃ v, e.unit v = g := .rfl

@[simp] theorem unit_mem_cone (v) : e.unit v ∈ e.cone := ⟨v, rfl⟩

@[simp] theorem smul_mem_cone (c : ℕ) (v) : c • e.unit v ∈ e.cone := nsmul_mem (e.unit_mem_cone v) c

theorem mem_cone_prod {g : (X.prod Y).G} : g ∈ (Embedded.prod (e := e) (e' := e')).cone ↔ g.1 ∈ e.cone ∧ g.2 ∈ e'.cone :=
  ⟨fun ⟨v, h⟩ => h ▸ ⟨⟨v ∘ .inl, rfl⟩, v ∘ .inr, rfl⟩, fun ⟨⟨v, a⟩, w, b⟩ => ⟨Sum.elim v w, Prod.ext a b⟩⟩

theorem unit_injective : Injective e.unit := fun _ _ h => funext fun i => Nat.cast_injective (congrFun (e.degree.injective h) i)

theorem sub_mem_cone {v w} (l : v ≤ w) : e.unit w - e.unit v ∈ e.cone := by obtain ⟨w, rfl⟩ := exists_add_of_le l; simp [unit_plus]

theorem eq_zero_of_notMem {a} (m : a ∈ X.deg g) (n : g ∉ e.cone) : a = 0 := (e.exists_unit_of_mem m).resolve_right fun ⟨v, h⟩ => n ⟨v, h.symm⟩

theorem unit_induction {C : (S.ι → ℕ) → X.A → Prop} (one : ∀ c, C 0 (algebraMap k _ c)) (zero : ∀ v, C v 0) (add : ∀ v a b, C v a → C v b → C v (a + b))
    (mul : ∀ v i j, ∀ a ∈ X.deg (e.unit v), C v a → C (v + Pi.single i 1) (a * (e.system i).val j)) {v a} (m : a ∈ X.deg (e.unit v)) : C v a := by
  refine e.form_induction (C := fun g a => ∀ v, e.unit v = g → C v a) (fun c v h => e.unit_injective (h.trans e.unit_nought.symm) ▸ one c)
    (fun _ v _ => zero v) (fun _ _ _ a b v h => add _ _ _ (a v h) (b v h)) (fun g i j a m h v q => ?_) m v rfl
  by_cases n : g ∈ e.cone
  · obtain ⟨w, rfl⟩ := e.mem_cone.1 n
    rw [← unit_single, ← unit_plus] at q
    exact e.unit_injective q ▸ mul w i j a m (h w rfl)
  · simpa [e.eq_zero_of_notMem m n] using zero v

variable {e} in
theorem GoodFrom.at (r : e.GoodFrom E g) (m : h - g ∈ e.cone) : E.Good h := have ⟨v, q⟩ := m; r.good v (add_eq_of_eq_sub' q)

variable {e} in
theorem GoodFrom.up (r : e.GoodFrom E g) {d} (m : d ∈ e.cone) (q : g + d = h := by first | rfl | abel | module) : e.GoodFrom E h :=
  have ⟨v, p⟩ := m; r.add v (by rw [← q, ← p]; rfl)

theorem exists_cone (x : X.Point) (g h) : ∃ s : X.Form, s.val ∉ x.ideal ∧ s.deg + g - h ∈ e.cone :=
  have ⟨_, s, n, q⟩ := e.exists_notMem x g h; ⟨s, n, by simp [q]⟩

theorem surjOn_of_cone (π : F ⟶ E) (h : ∀ d, d - g ∈ e.cone → ∀ m ∈ E.deg d, ∃ f, π f = m) : X.SurjOn .univ π.hom :=
  Mod.surjOn_of_deg π fun x _ d _ m => have ⟨s, n, c⟩ := e.exists_cone x d g; ⟨_, n, h _ c _ (E.smul_mem s.mem m)⟩

def above (E : X.Mod) (g : X.G) : Submodule X.A E := E.spanDeg {d | d - g ∈ e.cone}

instance : E.Homog (e.above E g) := inferInstanceAs (E.Homog (E.spanDeg _))

theorem mem_above {m} (hm : m ∈ E.deg h) (c : h - g ∈ e.cone) : m ∈ e.above E g := Mod.mem_spanDeg hm c

theorem proj_above {m} (hm : m ∈ e.above E g) (n : h - g ∉ e.cone) : E.proj h m = 0 := by
  suffices ∀ a : X.A, E.proj h (a • m) = 0 by simpa using this 1
  refine Submodule.span_induction (fun m ⟨d, c, hm⟩ a => ?_) (by simp) (by simp +contextual) (fun b _ _ x a => by simpa [mul_smul] using x (a * b)) hm
  rw [E.proj_smul_right hm, e.eq_zero_of_notMem (X.O.proj_mem (h - d) a) fun c' => n (by simpa using add_mem c' c), zero_smul]

variable {e} in
theorem GoodFrom.eq_zero (r : e.GoodFrom E g) {m} (hm : m ∈ e.above E g) (t : m ∈ X.torsion E) : m = 0 :=
  E.mem_of_proj_mem (S := ⊥) fun h => (em _).elim (fun c => (r.at c).eq_zero (E.proj_mem h m) (E.proj_mem_of_mem t h)) (e.proj_above hm)

theorem exists_cover [IsNoetherianRing k] : ∃ c, e.GoodFrom X.O (e.unit c) ∧ ∀ (E : X.Mod) [Module.Finite X.A E] (g), e.GoodFrom E g →
    ∃ (n : ℕ) (π : (Mod.pi fun _ : Fin n => X.O.twist (-(g + e.unit c))) ⟶ E),
      (∀ d, d - (g + e.unit c) ∈ e.cone → ∀ m ∈ E.deg d, ∃ f, π f = m) ∧ e.GoodFrom (Mod.ker π) (g + e.unit c + e.unit c) := by
  obtain ⟨c, o⟩ := e.exists_goodFrom X.O
  obtain ⟨c, l, big⟩ := exists_ge_ge c fun i => Fintype.card (S.factor i).Var
  replace o := o.mono l
  refine ⟨c, o, fun E _ g r => ?_⟩
  obtain ⟨n, v, span⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 (inferInstance : Module.Finite k (E.deg (g + e.unit c))))
  let π : (Mod.pi fun _ : Fin n => X.O.twist (-(g + e.unit c))) ⟶ E :=
    ⟨Fintype.linearCombination X.A v, fun h => by
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ => E.smul_mem' (Mod.mem_pi.1 h i) (span.le (Submodule.subset_span ⟨i, rfl⟩)) (neg_add_cancel_right ..)⟩
  have onto (d) (h : d - (g + e.unit c) ∈ e.cone) : ∀ m ∈ E.deg d, m ∈ π.hom.range := by
    obtain ⟨w, h⟩ := e.mem_cone.1 h
    rw [← add_eq_of_eq_sub' h]
    clear h
    induction w using Jets.steps with intro m hm
    | zero => exact (Fintype.range_linearCombination X.A v).ge (Submodule.span_subset_span k X.A _ (span.ge (by simpa using hm)))
    | succ w i ih =>
      obtain ⟨f, hf, rfl⟩ := Mod.exists_sum_smul (s := (e.system i).form) (e.system i).irr_le (fun T => r.at <| by
        have := add_mem (e.sub_mem_cone (v := #T • Pi.single i 1) (w := c) fun l => by
          by_cases h : l = i; exacts [by simpa [h] using (card_le_univ T).trans (big i), by simp [h]]) (e.unit_mem_cone (w + Pi.single i 1))
        rw [unit_times, unit_single] at this
        convert this using 1; simp; abel) hm
      exact sum_mem fun j _ => Submodule.smul_mem _ _ (ih _ (E.mem_of_eq (hf j) (by simp [unit_plus, unit_single]; abel)))
  refine ⟨n, π, onto, fun w => Mod.good_ker π ((Mod.surjOn_univ π).1 (e.surjOn_of_cone π onto))
    (Mod.good_pi.2 fun _ => Mod.good_twist.2 (o.good w (by abel))) (r.good (c + c + w) (by simp only [unit_plus]; abel)) (onto _ ?_)⟩
  exact e.mem_cone.2 ⟨c + w, by rw [unit_plus]; abel⟩

structure Short (i : E ⟶ F) (π : F ⟶ H) : Prop where
  left : e.GoodFrom E 0
  middle : e.GoodFrom F 0
  right : e.GoodFrom H 0
  zero (m) : π (i m) = 0
  out : X.ShortExact i.hom π.hom

structure _root_.GaussianVarieties.Jets.ExactAt (i : E ⟶ F) (π : F ⟶ H) (g : X.G) : Prop where
  inj : ∀ m ∈ E.deg g, i m = 0 → m = 0
  exact : ∀ f ∈ F.deg g, π f = 0 → ∃ m, i m = f
  onto : ∀ m ∈ H.deg g, ∃ f, π f = m

variable {e} {i : E ⟶ F} {π : F ⟶ H}

theorem _root_.GaussianVarieties.Jets.exactAt (s : X.ShortExact i.hom π.hom) (a : E.Good g) (b : F.Good g) (c : H.Good g) : Jets.ExactAt i π g :=
  ⟨fun m h z => a.eq_zero h (s.inj m z), fun _ h z => (a.exact s b h z).imp fun _ => And.right, fun _ h => (Mod.Good.surjOn s (a.higher 0) b c h).imp fun _ => And.right⟩

theorem Short.exactAt (s : e.Short i π) (c : g ∈ e.cone) : Jets.ExactAt i π g :=
  Jets.exactAt s.out (s.left.at (by simpa)) (s.middle.at (by simpa)) (s.right.at (by simpa))

theorem Short.of (middle : e.GoodFrom F 0) (right : e.GoodFrom H 0) (zero : ∀ m, π (i m) = 0) (h : ∀ g ∈ e.cone, Jets.ExactAt i π g) : e.Short i π := by
  have h' (g) (c : g - 0 ∈ e.cone) := h g (by simpa using c)
  have s : X.ShortExact i.hom π.hom := .of_on
    (Mod.injOn_of_deg i fun x _ d _ m z => have ⟨s, n, c⟩ := e.exists_cone x d 0; ⟨_, n, (h' _ c).inj _ (E.smul_mem s.mem m) (by simp [z])⟩)
    (Mod.exactOn_of_deg i π zero fun x _ d _ m z => have ⟨s, n, c⟩ := e.exists_cone x d 0; ⟨_, n, (h' _ c).exact _ (F.smul_mem s.mem m) (by simp [z])⟩)
    (e.surjOn_of_cone π fun _ c => (h' _ c).onto)
  refine ⟨fun v => ?_, middle, right, zero, s⟩
  have x := h (0 + e.unit v) (by simp)
  refine .of (fun m hm t => x.inj m hm ((middle v).eq_zero (i.map_mem hm) fun a h => (t a h).imp fun _ z => by rw [← map_smul, z, map_zero])) (fun c m => ?_)
    fun | n + 1 => s.bot₁ ((right v).higher n) ((middle v).higher _) | 0 => (Submodule.eq_bot_iff _).2 fun c m => ?_
  · obtain ⟨f, hf, q⟩ := (middle v).exists ((Mod.mapH i 0).map_mem m)
    obtain ⟨m, rfl⟩ := x.exact f hf ((right v).eq_zero (π.map_mem hf) (toH_eq_zero.1 (by rw [← mapH_toH, q]; exact (s.exact₂ 0).apply_apply_eq_zero c)))
    exact ⟨m, s.injective (by simpa using q)⟩
  · obtain ⟨c, m', rfl⟩ := s.exists₁ m (((middle v).higher 0).le ((Mod.mapH i 1).map_mem m))
    obtain ⟨c, hc, rfl⟩ := (right v).exists m'
    obtain ⟨f, rfl⟩ := x.onto c hc
    rw [← mapH_toH]; exact (s.exact₃ 0).apply_apply_eq_zero _

theorem GoodFrom.push {N : Y.Mod} (r : e'.GoodFrom N 0) (f : Map Y X) (hf : ∀ g ∈ e.cone, f.deg g ∈ e'.cone) : e.GoodFrom (f.push N) 0 :=
  e.goodFrom_push (e' := e') f (fun v => (hf _ (e.unit_mem_cone v)).imp fun _ => Eq.symm) (by simpa)

theorem Short.push {E F H : Y.Mod} {i : E ⟶ F} {π : F ⟶ H} (s : e'.Short i π) (f : Map Y X) (hf : ∀ g ∈ e.cone, f.deg g ∈ e'.cone) :
    e.Short (f.pushMap i) (f.pushMap π) := by
  refine .of (s.middle.push f hf) (s.right.push f hf)
    (fun m => congr($(f.push_ext (u := f.pushMap i ≫ f.pushMap π) (v := 0) (by simp [s.zero])).hom m)) fun g c => ?_
  have x := s.exactAt (hf g c)
  exact ⟨fun m h z => f.push_eq h (zero_mem _) ((x.inj _ (f.fromPush_mem h) (by rw [← f.fromPush_pushMap, z, map_zero])).trans (map_zero _).symm),
    fun m h z => f.exists_pushMap i h (x.exact _ (f.fromPush_mem h) (by rw [← f.fromPush_pushMap, z, map_zero])),
    fun m h => f.exists_pushMap π h (x.onto _ (f.fromPush_mem h))⟩

theorem Short.twist (s : e.Short i π) (c : g ∈ e.cone) : e.Short (Mod.twistMap i g) (Mod.twistMap π g) :=
  ⟨goodFrom_twist.2 (s.left.up c), goodFrom_twist.2 (s.middle.up c), goodFrom_twist.2 (s.right.up c), s.zero, s.out⟩

end Embedded

namespace Jets

theorem sum_map_pi (Φ : X.Mod ⥤ Y.Mod) [Φ.Additive] {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → X.Mod) (m) :
    ∑ i, Φ.map (Mod.piIncl F i) (Φ.map (Mod.piProj F i) m) = m := by
  have : ∑ i, Mod.piProj F i ≫ Mod.piIncl F i = 𝟙 _ := Mod.hom_ext fun m => by simp [univ_sum_single]
  simpa using congr((Φ.map $this).hom m)

theorem exists_good_functor [IsNoetherianRing k] (e : Embedded X S) (Y : Variety k) : ∃ c, ∀ (Φ : X.Mod ⥤ Y.Mod) [Φ.Additive] (d : Y.G) (g : X.G),
    (∀ {E F H : X.Mod} (i : E ⟶ F) (π : F ⟶ H), (∀ m, π (i m) = 0) → X.ShortExact i.hom π.hom → Y.ShortExact (Φ.map i).hom (Φ.map π).hom) →
    (∀ h, g - h ∈ e.cone → (Φ.obj (X.O.twist (-h))).Good d) →
    (∀ {F H : X.Mod} (π : F ⟶ H), (∀ h, h - g ∈ e.cone → ∀ m ∈ H.deg h, ∃ f, π f = m) → ∀ m ∈ (Φ.obj H).deg d, ∃ f, Φ.map π f = m) →
    ∀ (E : X.Mod) [Module.Finite X.A E], e.GoodFrom E (g - e.unit c) → (Φ.obj E).Good d := by
  obtain ⟨c, -, cover⟩ := e.exists_cover
  obtain ⟨r, res⟩ := exists_good_of_resolved Y
  refine ⟨(2 * r) • c, fun Φ _ d g exact line onto E fin good => res
    (fun n M => ∃ E : X.Mod, Module.Finite X.A E ∧ e.GoodFrom E (g - (2 * n) • e.unit c) ∧ M = Φ.obj E) d ?_ _ ⟨E, fin, e.unit_times .. ▸ good, rfl⟩⟩
  rintro n _ ⟨E, fin, good, rfl⟩
  obtain ⟨N, π, surj, ker⟩ := cover E _ good
  have pos : g - (g - (2 * (n + 1)) • e.unit c + e.unit c) ∈ e.cone := by convert e.smul_mem_cone (2 * n + 1) c using 1; module
  replace surj (h) (m : h - g ∈ e.cone) := surj h (by simpa using add_mem m pos)
  refine ⟨_, _, Φ.map (Mod.incl _ π.hom.ker), Φ.map π, ⟨_, inferInstance, ker.up (zero_mem _) (by module), rfl⟩, ?_,
    exact _ _ (fun m => m.2) (.ker ((Mod.surjOn_univ π).1 (e.surjOn_of_cone π surj))), fun m => ?_, onto π surj⟩
  · exact (Mod.good_pi.2 fun _ : Fin N => line _ pos).retract (Mod.piLift fun i => Φ.map (Mod.piProj _ i))
      (Mod.piDesc fun i => Φ.map (Mod.piIncl (fun _ => _) i)) fun m => .trans (by simp) (sum_map_pi Φ _ m)
  · simpa using congr((Φ.map $(Mod.hom_ext (f := Mod.incl _ π.hom.ker ≫ π) (g := 0) fun m => m.2)).hom m)

end Jets
end GaussianVarieties
