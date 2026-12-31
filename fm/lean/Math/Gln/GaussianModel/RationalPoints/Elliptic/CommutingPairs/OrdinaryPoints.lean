import Gln.GaussianModel.RationalPoints.Elliptic.CoordinateFormula

noncomputable section
namespace GaussianFoundations.Points
open Variety
variable {k : Type} [Field k] {ι κ μ X Y V V' : Type} [Finite ι] [Finite κ] [Variety k X] [Variety k Y]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] {E : X → Submodule k (ι → k)} {x : ι → V}

theorem act_linear (f : Matrix κ ι k) (g : V →ₗ[k] V') (x : ι → V) : (act f fun i => g (x i)) = fun a => g (act f x a) := funext (act_natural f x g)

variable (V) in
def ordinary (A : Submodule k (ι → k)) : Submodule k (ι → V) := ⨅ g : V →ₗ[k] k, A.comap (g.compLeft ι)

section
variable {A : Submodule k (ι → k)} {B : Submodule k (κ → k)}

omit [Finite ι] in
theorem mem_ordinary : x ∈ ordinary V A ↔ ∀ g : V →ₗ[k] k, (fun i => g (x i)) ∈ A := Submodule.mem_iInf _

omit [Finite ι] in
theorem ext_dual {x y : ι → V} (h : ∀ g : V →ₗ[k] k, (fun i => g (x i)) = fun i => g (y i)) : x = y :=
  funext fun i => sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff k _).1 fun g => by rw [map_sub, congrFun (h g) i, sub_self]

omit [Finite ι] in
theorem mem_ordinary_span {v : ι → k} : x ∈ ordinary V (k ∙ v) ↔ ∃ w, x = fun i => v i • w := by
  simp only [mem_ordinary, Submodule.mem_span_singleton]
  refine ⟨fun h => ?_, by rintro ⟨w, rfl⟩ g; exact ⟨g w, by ext; simp [mul_comm]⟩⟩
  obtain rfl | n := eq_or_ne v 0
  · exact ⟨0, ext_dual (k := k) fun g => by obtain ⟨a, e⟩ := h g; rw [← e]; ext; simp⟩
  obtain ⟨j, n : v j ≠ 0⟩ := Function.ne_iff.1 n
  refine ⟨(v j)⁻¹ • x j, ext_dual (k := k) fun g => ?_⟩
  obtain ⟨a, e⟩ := h g
  ext i; simp [← congrFun e _]; field_simp

theorem exists_section {f : Matrix κ ι k} (e : A.map (actₗ k f) = B) : ∃ s : Matrix ι κ k, (∀ v, act s v ∈ A) ∧ ∀ v ∈ B, act f (act s v) = v := by
  subst e
  obtain ⟨s, hs⟩ := ((actₗ k f).submoduleMap A).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (LinearMap.submoduleMap_surjective _ _))
  obtain ⟨t, rfl⟩ := s.exists_extend
  exact ⟨matrixOf (A.subtype ∘ₗ t), by simp, fun v h => by simpa using congr(($hs ⟨v, h⟩).1)⟩

theorem ordinary_map (f : Matrix κ ι k) (A : Submodule k (ι → k)) : ordinary V (A.map (actₗ k f)) = (ordinary V A).map (actₗ V f) := by
  obtain ⟨s, m, e⟩ := exists_section (f := f) (A := A) rfl
  apply le_antisymm
  · refine fun y h => ⟨act s y, mem_ordinary.2 fun g => act_linear s g y ▸ m _, ext_dual (k := k) fun g => ?_⟩
    rw [actₗ_apply, ← act_linear, ← act_linear, e _ (mem_ordinary.1 h g)]
  · rintro _ ⟨x, h, rfl⟩; exact mem_ordinary.2 fun g => ⟨_, mem_ordinary.1 h g, act_linear ..⟩

end

variable [Ground k]

theorem Subbundle.exists_difference (f : Matrix κ ι k) {F G} (h : Subbundle E) (h' : Subbundle F) (b : Subbundle G)
    (e : ∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v ∈ F p) : ∃ u : Matrix κ (ι ⊕ κ) k, (Subbundle fun p => (submoduleDirectSum (E p) (F p)).map (actₗ k u)) ∧
      ∀ {V : Type} [AddCommGroup V] [Module k V] (z : ι ⊕ κ → V), act u z = (fun a => z (.inr a)) - act f fun i => z (.inl i) := by
  let u := scalarMatrixOf k fun (z : ι ⊕ κ → _) a => z (.inr a) - act f (fun i => z (.inl i)) a
  have hu {V : Type} [AddCommGroup V] [Module k V] (z : ι ⊕ κ → V) : act u z = (fun a => z (.inr a)) - act f fun i => z (.inl i) := act_scalarMatrix_of_formula ..
  have s := h.subbundle_directSum h'
  have r p : Module.finrank k ((submoduleDirectSum (E p) (F p)).map (actₗ k u)) + Module.finrank k (G p) = Module.finrank k (submoduleDirectSum (E p) (F p)) := by
    rw [← ((actₗ k u).domRestrict _).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
    congr 1
    have n (z : LinearMap.ker ((actₗ k u).domRestrict (submoduleDirectSum (E p) (F p)))) := sub_eq_zero.1 ((hu z.1.1).symm.trans z.2)
    exact LinearEquiv.finrank_eq <| .symm
      { toFun z := ⟨fun i => z.1.1 (.inl i), (e ..).2 ⟨z.1.2.1, n z ▸ z.1.2.2⟩⟩
        invFun v := ⟨⟨Sum.elim v (act f v), (e ..).1 v.2⟩, by simp [hu]⟩
        left_inv z := by ext (i | a); exacts [rfl, (congrFun (n z) a).symm]
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  exact ⟨u, s.map u (fun _ => rfl) fun p p' => by linarith [r p, r p', s.rank_eq p p', b.rank_eq p p'], hu⟩

namespace VPoint

open Classical in
variable (V) in
def const (p : X) : VPoint X V where
  base := ⊤
  pull E := if Subbundle E then ordinary V (E p) else ⊥
  junk h := by simp [h]
  mem_top := by simp [mem_ordinary]
  bot := by intros; ext; simpa [← Pi.zero_def] using mem_ordinary_span (k := k) (V := V) (v := 0)
  maps f E F h h' l x := by simp only [h, h', ite_true, mem_ordinary, ← act_linear]; exact fun m g => l p _ (m g)
  inter f E G F h h' b e x := by simp +contextual [h, h', b, mem_ordinary, ← act_linear, e]
  onto f E F h h' e y := by simp [h, h', ← e, ordinary_map]

@[simp] theorem const_base (p : X) : (const V p).base = ⊤ := rfl
theorem const_apply (p : X) (h : Subbundle E) : const V p E = ordinary V (E p) := by simp [const, h]

@[simp] theorem map_const (p : X) {φ : X → Y} (m : Morphism φ) : (const V p).map φ = const V (φ p) :=
  ext fun _ _ _ h => by rw [map_apply _ _ h, const_apply _ h, const_apply _ (m.pull h)]

variable (P Q : VPoint X V)

def Descends (g : V →ₗ[k] V') : Prop :=
  ∃ Q : VPoint X V, ∀ ⦃ι : Type⦄ [Finite ι] ⦃E : X → Submodule k (ι → k)⦄, Subbundle E → ∀ x, x ∈ Q E ↔ x ∈ P E ∧ ∀ i, g (x i) = 0

theorem Descends.of_injOn {g : V →ₗ[k] V'} (h : ∀ v ∈ P.base, g v = 0 → v = 0) : P.Descends g :=
  ⟨⟨⟨⊥, fun _ => ⊥, by simp, by simp [funext_iff], rfl, by simp, by simp⟩, by simp⟩, fun ι _ E _ x =>
    ⟨by simp +contextual, fun ⟨m, e⟩ => funext fun i => h _ (P.mem_base m i) (e i)⟩⟩

variable {P} in
theorem Descends.inter {g : V →ₗ[k] V'} (d : P.Descends g) (f : Matrix κ ι k) {F G} (h : Subbundle E) (h' : Subbundle F) (b : Subbundle G)
    (e : ∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v ∈ F p) {y} (m : x ∈ P E) (m' : y ∈ P F) (c : ∀ a, g (y a) = g (act f x a)) :
    ∃ z ∈ P G, ∀ i, g (z i) = g (x i) := by
  obtain ⟨Q, q⟩ := d
  obtain ⟨u, t, hu⟩ := h.exists_difference f h' b e
  have s := h.subbundle_directSum h'
  obtain ⟨z, n, o⟩ := Q.onto u s t (fun _ => rfl) <| (q t _).2
    ⟨P.maps u s t (fun p v m => ⟨v, m, rfl⟩) (x := Sum.elim x y) (by simp [P.apply_submoduleDirectSum h h', m, m']), by simp [hu, c]⟩
  rw [q s, P.apply_submoduleDirectSum h h', mem_submoduleDirectSum] at n
  refine ⟨_, P.inter f h h' b e (sub_mem m n.1.1) ?_, by simp [n.2]⟩
  convert sub_mem m' n.1.2 using 1
  simp only [hu, Sum.elim_inl, Sum.elim_inr] at o
  rw [act_sub]; linear_combination (norm := module) o

def push (g : V →ₗ[k] V') (d : P.Descends g) : VPoint X V' where
  base := P.base.map g
  pull {ι} _ E := (P E).map (g.compLeft ι)
  junk h := by simp [P.junk h]
  mem_top := by simp [funext_iff, Classical.skolem, forall_and]
  bot := by simp
  maps f E F h h' l := by rintro _ ⟨x, m, rfl⟩; exact ⟨_, P.maps f h h' l m, (act_linear ..).symm⟩
  inter f E G F h h' b e := by
    rintro _ ⟨x, m, rfl⟩ ⟨y, m', c⟩
    obtain ⟨z, m, e⟩ := d.inter f h h' b e m m' fun a => (congrFun c a).trans (act_natural ..)
    exact ⟨z, m, funext e⟩
  onto f E F h h' e := by
    rintro _ ⟨y, m, rfl⟩
    obtain ⟨x, n, rfl⟩ := P.onto f h h' e m
    exact ⟨_, ⟨x, n, rfl⟩, act_linear ..⟩

@[simp] theorem push_base (g : V →ₗ[k] V') (d) : (P.push g d).base = P.base.map g := rfl
theorem mem_push {g : V →ₗ[k] V'} {d y} : y ∈ P.push g d E ↔ ∃ x ∈ P E, (fun i => g (x i)) = y := .rfl

def comap (g : V' →ₗ[k] V) (j : Function.Injective g) (r : P.base ≤ LinearMap.range g) : VPoint X V' where
  base := P.base.comap g
  pull {ι} _ E := (P E).comap (g.compLeft ι)
  junk h := by ext; simp [P.junk h, funext_iff, map_eq_zero_iff g j]
  mem_top := by simp
  bot := by intros; ext; simp [funext_iff, map_eq_zero_iff g j]
  maps f E F h h' l x m := show (fun a => g (act f x a)) ∈ P F from act_linear f g x ▸ P.maps f h h' l m
  inter f E G F h h' b e x m m' := P.inter f h h' b e m ((act_linear f g x).symm.subst (motive := (· ∈ P F)) m')
  onto f E F h h' e y m := by
    obtain ⟨x, m, e⟩ := P.onto f h h' e m
    choose z hz using fun i => r (P.mem_base m i)
    obtain rfl := funext hz
    exact ⟨z, m, funext fun a => j ((act_natural ..).symm.trans (congrFun e a))⟩

@[simp] theorem comap_base (g : V' →ₗ[k] V) (j r) : (P.comap g j r).base = P.base.comap g := rfl
@[simp] theorem mem_comap_iff {g : V' →ₗ[k] V} {j r y} : y ∈ P.comap g j r E ↔ (fun i => g (y i)) ∈ P E := .rfl

def MapsTo (Q : VPoint X V') (g : V →ₗ[k] V') : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃E : X → Submodule k (ι → k)⦄ ⦃x⦄, x ∈ P E → (fun i => g (x i)) ∈ Q E

variable {P} in
theorem MapsTo.of_line {Q : VPoint X V'} {g : V →ₗ[k] V'} (b : ∀ v ∈ P.base, g v ∈ Q.base)
    (l : ∀ j, ∀ x ∈ P fun p => line (proj p j), (fun i => g (x i)) ∈ Q fun p => line (proj p j)) : P.MapsTo Q g := fun ι _ E x => by
  by_cases h : Subbundle E
  · obtain ⟨α, β, _, _, j, u, f, e⟩ := h.exists_formula
    rw [e, e]
    rintro ⟨z, ⟨m, m'⟩, rfl⟩
    refine ⟨fun i => g (z i), ⟨Q.mem_top.2 fun i => b _ (P.mem_top.1 m i), mem_piSubmodule.2 fun a => ?_⟩, act_linear ..⟩
    simpa [act_natural] using l _ _ (mem_piSubmodule.1 m' a)
  · simp +contextual [P.junk h, ← Pi.zero_def]

def restrict (e : Module.End k V) (i : ∀ v, e (e v) = e v) (h : P.MapsTo P e) : VPoint X V where
  base := P.base ⊓ LinearMap.eqLocus e 1
  pull E := P E ⊓ .pi .univ fun _ => LinearMap.eqLocus e 1
  junk h := by simp [P.junk h]
  mem_top := by simp [forall_and]
  bot := by simp
  maps f E F b b' l x m := ⟨P.maps f b b' l m.1, by simp_all [← act_natural]⟩
  inter f E G F b b' c e x m m' := ⟨P.inter f b b' c e m.1 m'.1, m.2⟩
  onto f E F b b' c y m := by
    obtain ⟨x, n, rfl⟩ := P.onto f b b' c m.1
    exact ⟨_, ⟨h n, by simp [i]⟩, by simp_all [act_linear]⟩

@[simp] theorem mem_restrict {e i h} : x ∈ P.restrict e i h E ↔ x ∈ P E ∧ ∀ i, e (x i) = x i := by simp [restrict]
@[simp] theorem mem_restrict_base {e i h v} : v ∈ (P.restrict e i h).base ↔ v ∈ P.base ∧ e v = v := .rfl

def direct (d : Disjoint P.base Q.base) : VPoint X V where
  base := P.base ⊔ Q.base
  pull E := P E ⊔ Q E
  junk h := by simp [P.junk h, Q.junk h]
  mem_top := by simp [Submodule.mem_sup, funext_iff, Classical.skolem, forall_and]
  bot := by simp
  maps f E F b b' l x h := by
    obtain ⟨x, m, y, n, rfl⟩ := Submodule.mem_sup.1 h
    simpa using Submodule.add_mem_sup (P.maps f b b' l m) (Q.maps f b b' l n)
  inter f E G F b b' c e x h m' := by
    obtain ⟨x, m, y, n, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨x', m', y', n', s⟩ := Submodule.mem_sup.1 m'
    have t (P : VPoint X V) {x} (m : x ∈ P E) := P.mem_top.1 (P.maps f b (.const ⊤) (by simp) m)
    obtain rfl : x' = act f x := funext fun a => sub_eq_zero.1 <| Submodule.disjoint_def.1 d _ (sub_mem (P.mem_base m' a) (t P m a)) <| by
      convert sub_mem (t Q n a) (Q.mem_base n' a) using 1
      simpa [sub_eq_sub_iff_add_eq_add, add_comm] using congrFun s a
    exact Submodule.add_mem_sup (P.inter f b b' c e m m') (Q.inter f b b' c e n (by simp_all))
  onto f E F b b' c y := by rw [P.image_eq f b b' c, Q.image_eq f b b' c, ← Submodule.map_sup]; exact id

@[simp] theorem direct_base (d) : (P.direct Q d).base = P.base ⊔ Q.base := rfl
@[simp] theorem direct_apply (d) : P.direct Q d E = P E ⊔ Q E := rfl

end VPoint
end GaussianFoundations.Points
