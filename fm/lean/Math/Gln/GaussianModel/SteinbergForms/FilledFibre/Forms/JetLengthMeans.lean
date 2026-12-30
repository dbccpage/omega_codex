import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.MatrixAsOperator
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.ValuesAndJets

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open SteinbergRankThree.Bop (toMap)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

namespace FilledFibreForms
variable {Y : Frames n K} {ι μ : Type} [Fintype ι] [Fintype μ] {θ : ℝ}

omit [SteinbergRankThree.Datum] in
theorem length_le_excess {ι : Type} [Finite ι] {M N : K.Mod ι} {A} (p : 0 ≤ θ) (l : twist θ M ≤ N) (a : M ⊓ sub A ≤ N) : len M N ≤ θ * exc (span M) A := by
  have h : len M (twist θ M ⊔ M ⊓ sub A) = len (M ⊔ sub A) (twist θ (M ⊔ sub A)) := by
    rw [Hom.map_sup, twist_sub, len_sup_of_le le_sup_right, inf_comm, ← sup_inf_assoc_of_le _ (twist_le M p), len_inf']
  grw [len_mono_right M (sup_le l a), h, len_twist_eq_freeRk _ p, freeRk, Hom.map_sup, Hom.map_sup, span_sub, core_sub, ← rk_mono (le_sup_right (a := core M))]
  rw [excess_eq_rank_sub_rank_inf₂]; gcongr _ * ?_; linarith [rk_sup_add_inf (span M) A]

variable (Y) in
structure Rep where
  m : Type
  [finite : Finite m]
  V : K.Sub m
  φ : Y.ringOff Y.sites →+* Bop K
  const (c o) : φ (Y.constOff c o) = c
  stable (a) : (diag m (Bop.val (φ a))).image V ≤ V
  on_space : On Y.sites V
  on {S a} : (∀ y, (a.1 y).On S) → (φ a).On (Y.sites ∪ S)

namespace Rep
attribute [instance] finite

abbrev point (y : Y.Pt) : Rep Y where
  m := Unit
  V := ⊤
  φ := (Pi.evalRingHom (fun _ => Bop K) y).comp (Y.ringOff Y.sites).subtype
  const _ _ := rfl
  stable _ := le_top
  on_space := Class.top _
  on h := (h y).mono Set.subset_union_right

abbrev jets (v : Y.Vertex) (E : Divisor n) : Rep Y where
  m := Fin (Y.dim E)
  V := v.jets E
  φ := ⟨⟨⟨(v.value ·), v.value_one⟩, fun a b => v.value_mul a.2.1.choose_spec b.2.1.choose_spec a.2.2 b.2.2⟩, v.value_zero,
    fun a b => v.value_add (Y.forms_mono le_sup_left a.2.1.choose_spec) (Y.forms_mono le_sup_right b.2.1.choose_spec) a.2.2 b.2.2⟩
  const _ := v.value_const
  stable := fun ⟨a, ⟨D, h⟩, o⟩ => by
    change (v.onJets E a).image _ ≤ _
    rw [← Lin.Map.image_comp, ← v.jet_act (E := D + E) E (by simpa) o, Lin.Map.image_comp]
    exact (Lin.Map.image_mono _ le_top).trans (v.range_le ..)
  on_space := Class.HasMap.image (v.on_jet E E) (Class.top _)
  on := fun {S a} o => by
    obtain ⟨a, ⟨D, h⟩, off⟩ := a
    obtain ⟨T, c, t⟩ := Y.exists_on h
    refine ⟨Y.sites ∪ T ∩ S, by gcongr; simp, Y.countable.union (c.mono (by simp)), fun g f => ?_⟩
    have e : g • a = a := funext fun y => ((t y).inter (o y)).fixed fun s m => f s (.inr m)
    change perm g (Bop.val (v.value a)).graph = (Bop.val (v.value a)).graph
    rw [Hom.map_graph, ← Bop.val_perm, ← v.value_perm h off fun s m => f s (.inl m), e]

variable (ρ : Rep Y) (l l' : List (ι → Y.ringOff Y.sites))

def op : Y.ringOff Y.sites →+* K.Map ρ.m ρ.m := (diag ρ.m).comp (Bop.val.comp ρ.φ)
def row (r : ι → Y.ringOff Y.sites) : K.Map (ι × ρ.m) ρ.m := .cotuple fun j => ρ.op (r j)
theorem row_apply (r : ι → Y.ringOff Y.sites) (x) : sub.onMap (ρ.row r) x = ∑ j, sub.onMap (ρ.op (r j)) fun k => x (j, k) := by ext; simp [row]
theorem op_power (t) : ρ.op (Y.constOff _ (Bop.on_power _ t)) = scalarMap t := by simp [op, ρ.const, diag_scalarMap]

def cut (Z : K.Mod ρ.m) : K.Mod (ι × ρ.m) := sub (ρ.V.right ι) ⊓ ((toMap ((Matrix.of l.get).map ρ.φ)).left ρ.m).submodulePreimage (Z.right _)

theorem mem_cut {Z x} : x ∈ ρ.cut l Z ↔ (∀ j, (fun k => x (j, k)) ∈ sub ρ.V) ∧ ∀ r ∈ l, sub.onMap (ρ.row r) x ∈ Z := by
  simp only [cut, Lin.Sub.mem_inf, show sub (ρ.V.right ι) = (sub ρ.V).right ι by simp, mem_right, mem_preact, left_toMap_apply, List.forall_mem_iff_get, row_apply]; rfl
end Rep

def Exact (v : Y.Vertex) (E : Divisor n) (Φ : Rep Y → ℝ) : Prop :=
  ∃ g, Bdd g ∧ (∀ᶠ y in v.mean.ae, Φ (.point y) = g y) ∧ Φ (.jets v E) = rk (Y.frame E) * v.mean g

variable {v : Y.Vertex} {E : Divisor n}

namespace Exact
variable {Φ Ψ : Rep Y → ℝ}

theorem congr (h : Exact v E Φ) (e : ∀ ρ, Φ ρ = Ψ ρ) : Exact v E Ψ := funext e ▸ h
theorem add : Exact v E Φ → Exact v E Ψ → Exact v E fun ρ => Φ ρ + Ψ ρ := fun ⟨_, a, b, c⟩ ⟨_, d, e, f⟩ =>
  ⟨_, a.add d, (b.and e).mono fun _ h => congrArg₂ _ h.1 h.2, by rw [Weight.map_add, mul_add, ← c, ← f]⟩
theorem mul (r : ℝ) : Exact v E Φ → Exact v E fun ρ => r * Φ ρ := fun ⟨_, a, b, c⟩ =>
  ⟨_, (Bdd.const r).mul a, b.mono fun _ h => congr(r * $h), by rw [Weight.const_mul, mul_left_comm, ← c]⟩
protected theorem sub (h : Exact v E Φ) (k : Exact v E Ψ) : Exact v E fun ρ => Φ ρ - Ψ ρ := (h.add (k.mul (-1))).congr fun _ => by ring

theorem eq (h : Exact v E Φ) (b : Bdd fun y => Φ (.point y)) : Φ (.jets v E) = rk (Y.frame E) * v.mean fun y => Φ (.point y) :=
  let ⟨_, a, e, c⟩ := h; v.mean.congr_ae e b a ▸ c

theorem squeeze (h : ∀ ε > 0, ∃ Ψ Ξ, Exact v E Ψ ∧ Exact v E Ξ ∧ (∀ ρ, Ψ ρ ≤ Φ ρ ∧ Φ ρ ≤ Ξ ρ) ∧ Ξ (.jets v E) - Ψ (.jets v E) ≤ ε) : Exact v E Φ := by
  obtain ⟨g, b, e⟩ : ∃ g, Bdd g ∧ ∀ᶠ y in v.mean.ae, Φ (.point y) = g y := by
    obtain ⟨_, _, ⟨f, a, p, -⟩, ⟨g, b, q, -⟩, l, -⟩ := h 1 one_pos
    refine ⟨fun y => max (f y) (min (Φ (.point y)) (g y)), .of_abs_le (g := fun y => |f y| + |g y|) fun y => by grind, ?_⟩
    filter_upwards [p, q] with y p q; simp [← p, ← q, l]
  refine ⟨g, b, e, eq_of_forall_dist_le fun ε p => ?_⟩
  obtain ⟨_, _, ⟨f, a, p, x⟩, ⟨k, c, q, z⟩, l, d⟩ := h ε p
  have p := v.mean.mono_ae (f := f) (g := g) (by filter_upwards [p, e] with y p e using p ▸ e ▸ (l _).1)
  have q := v.mean.mono_ae (f := g) (g := k) (by filter_upwards [q, e] with y p e using p ▸ e ▸ (l _).2)
  exact abs_sub_le_iff.2 (by constructor <;> nlinarith [rk_nonneg (Y.frame E), l (.jets v E)])

theorem len_op (a t) : Exact v E fun ρ => len ((ρ.op a).act (lat ρ.V)) (ball t) := by
  obtain ⟨a, ⟨D, h⟩, o⟩ := a
  obtain ⟨s, z⟩ := v.exists_vanishes h
  refine ⟨_, bdd_lenIn a (s - v.height D) t, z.ae.mono fun y l => by simp [lenIn_eq l, Rep.op, Bop.lattice], (v.len_onJets h o E t).trans ?_⟩
  rw [← lenIn_eq ((v.vanishes_iff_value h o).1 z), v.lenIn_value _ _ h o]; rfl

theorem rk_op (a) : Exact v E fun ρ => rk (span ((ρ.op a).act (lat ρ.V))) :=
  ⟨_, bdd_rank a.1, .of_forall (by simp [Rep.op, Bop.rank]), by simp only [span_act, span_lat]; exact v.rk_onJets a.2.1.choose_spec a.2.2 E⟩

theorem matrix (f : Matrix μ ι (Y.ringOff Y.sites)) :
    (∀ t, Exact v E fun ρ => len (columns ρ.V (f.map ρ.φ)) (ball t)) ∧ Exact v E fun ρ => rk (span (columns ρ.V (f.map ρ.φ))) := by
  obtain ⟨S, c, o⟩ := Y.exists_sites fun p : μ × ι => (f p.1 p.2).2.1
  obtain ⟨r, u, w, a, b, h⟩ := exists_pack K ι μ (Y.countable.union c)
  have h (ρ : Rep Y) := h (f := f.map ρ.φ) (On.inl ρ.on_space) fun i j => ρ.on (o (i, j))
  let p := ∑ i, Y.constOff (u i) ((a i).mono (by simp)) * ∑ j, f i j * Y.constOff (w j) ((b j).mono (by simp))
  have e (ρ : Rep Y) : ρ.φ p = ∑ i, u i * ∑ j, f.map ρ.φ i j * w j := by simp [p, ρ.const]
  simp only [← e] at h
  exact ⟨fun t => ((len_op p t).mul r).congr fun ρ => ((h ρ).1 t).symm, ((rk_op p).mul r).congr fun ρ => (h ρ).2.symm⟩
end Exact

def IsCut (C : ∀ ρ : Rep Y, K.Mod (ι × ρ.m)) : Prop := ∃ l, C = fun ρ => ρ.cut l (ball 0)

theorem isCut (l : List (ι → Y.ringOff Y.sites)) (t) : IsCut fun ρ => ρ.cut l (ball t) :=
  ⟨l.map fun r j => Y.constOff _ (Bop.on_power _ (-t)) * r j, funext fun ρ => Lin.Sub.ext fun x => by
    have e : (scalarMap (-t)).submodulePreimage (ball 0) = (ball t : K.Mod ρ.m) := by
      simpa [(Lin.Map.injective_iff _).1 (scalarMap_bijective _).1] using preact_act (scalarMap (-t)) (ball t : K.Mod ρ.m)
    simp only [Rep.mem_cut, List.forall_mem_map, ← e, mem_preact]; simp [Rep.row_apply, Rep.op_power]⟩

namespace IsCut
variable {F G H : ∀ ρ : Rep Y, K.Mod (ι × ρ.m)}

theorem inf : IsCut F → IsCut G → IsCut fun ρ => F ρ ⊓ G ρ := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a ++ b, funext fun ρ => Lin.Sub.ext fun x => by simp only [Lin.Sub.mem_inf, Rep.mem_cut, List.forall_mem_append]; tauto⟩
protected theorem twist (t) : IsCut F → IsCut fun ρ => twist t (F ρ) := by
  rintro ⟨a, rfl⟩; convert isCut a t using 2; simp only [Rep.cut, Hom.map_inf, twist_sub, ← preact_twist, ball_right, twist_ball, add_zero]
theorem span_eq (h : IsCut F) (ρ) : span (F ρ) = ρ.V.right ι := by obtain ⟨a, rfl⟩ := h; simp [Rep.cut]
theorem lat_within (h : IsCut F) (ρ) : lat (ρ.V.right ι) ≲ F ρ := by
  obtain ⟨a, rfl⟩ := h
  exact .inf (lat_le_sub _).within ((columns_within (V := ρ.V) (t := 0) ((Matrix.of a.get).map ρ.φ)).imp fun _ h => by rwa [← act_le_iff, act_twist, lat_right, ball_right])

theorem len_lat (h : IsCut F) (t) : Exact v E fun ρ => len (twist t (lat (ρ.V.right ι))) (F ρ) := by
  obtain ⟨a, rfl⟩ := h
  refine ((Exact.matrix (.of a.get)).1 (-t + 0)).congr fun ρ => ?_
  have w := twist_within_iff (t := t).2 (columns_within (V := ρ.V) (t := 0) ((Matrix.of a.get).map ρ.φ))
  rw [columns, ← act_twist, ← lat_right] at w
  rw [← twist_ball, ← len_twist_left _ _ _ (columns_within _), columns, ← act_twist, ← lat_right, len_act_eq _ _ _ w]
  simp only [Rep.cut, ball_right]; rw [inf_comm, len_inf_of_le (twist_le_sub.2 (lat_le_sub _))]

theorem rk_span (h : IsCut F) : Exact v E fun ρ => rk (span (F ρ)) := ((Exact.rk_op 1).mul (Nat.card ι)).congr (by simp [h.span_eq])
theorem rk_core (h : IsCut F) : Exact v E fun ρ => rk (core (F ρ)) := by
  obtain ⟨a, rfl⟩ := id h
  refine (h.rk_span.sub (Exact.matrix (.of a.get)).2).congr fun ρ => ?_
  rw [h.span_eq, ← ((toMap ((Matrix.of a.get).map ρ.φ)).left ρ.m).rk_exact]; simp [Rep.cut, columns]

omit [SteinbergRankThree.Datum] in
private theorem between {ι : Type} [Finite ι] {P Q Z G : K.Mod ι} (l : P ≤ Q) (z : Z ≤ G) (w : Q ≲ Z) :
    len P G ≤ len Q G ∧ len Q G - len P G ≤ len Q Z - len P Z :=
  ⟨len_mono_left l _, by linarith [len_eq_of_le_left l G, len_eq_of_le_left l Z, len_mono_right Q (sup_le_sup_left z P)]⟩

theorem len_cut (f : IsCut F) (g : IsCut G) (p : 0 < θ) (l : ∀ ρ, twist θ (F ρ) ≤ G ρ) : Exact v E fun ρ => len (F ρ) (G ρ) := by
  have ex {G} (g : IsCut G) (t) : Exact v E fun ρ => len (twist t (lat (ρ.V.right ι)) ⊓ F ρ) (G ρ) :=
    (((f.inf g).len_lat t).sub (f.len_lat t)).congr fun ρ => by rw [len_inf_eq _ _ _ (twist_within_iff.2 ((f.inf g).lat_within ρ))]; ring
  refine .squeeze fun ε e => ?_
  generalize Rep.jets v E = ρ
  obtain ⟨A, -, a, t, w⟩ := exists_within_near (Y := F ρ) (M := sub (core (F ρ)) ⊔ lat (ρ.V.right ι)) (by simp [f.span_eq]) (by simp) (div_pos e p)
  refine ⟨_, _, ex g (-t), (ex g (-t)).add (((f.rk_span.sub f.rk_core).mul θ).sub (ex (f.twist θ) (-t))), fun ρ => ?_, ?_⟩
  · have := between (inf_le_right (a := twist (-t) (lat (ρ.V.right ι)))) (l ρ) (within_twist ..)
    rw [len_twist_eq_freeRk _ p.le, freeRk] at this; exact ⟨this.1, by linarith [this.2]⟩
  · rw [add_sub_cancel_left, ← freeRk, ← len_twist_eq_freeRk _ p.le, len_eq_of_le_left (inf_le_right (a := twist (-t) (lat (ρ.V.right ι)))) _, add_sub_cancel_right]
    refine (length_le_excess p.le le_sup_right ?_).trans ((lt_div_iff₀' p).1 a).le
    rw [twist_le_iff, Hom.map_sup, twist_sub] at w
    grw [le_inf w inf_le_left, sup_inf_assoc_of_le _ (sub_core_le _), sup_comm, sub_le_twist.2 (sub_core_le _)]

theorem len_core (h : IsCut H) (f : IsCut F) (g : IsCut G) (p : 0 < θ) (l : ∀ ρ, twist θ (F ρ) ≤ G ρ) :
    Exact v E fun ρ => len (sub (core (H ρ)) ⊓ F ρ) (G ρ) := by
  have ex {G} (g : IsCut G) (l : ∀ ρ, twist θ (F ρ) ≤ G ρ) (t) : Exact v E fun ρ => len (twist t (H ρ) ⊓ F ρ) (G ρ) :=
    ((h.twist t).inf f).len_cut g p fun ρ => le_trans (by gcongr; exact inf_le_right) (l ρ)
  have top : Exact v E fun ρ => len (sub (core (H ρ)) ⊓ F ρ) (twist θ (F ρ)) := ((h.rk_core.sub (h.inf f).rk_core).mul θ).congr fun ρ => by
    have := len_twist_eq_freeRk (sub (core (H ρ)) ⊓ F ρ) p.le
    rw [Hom.map_inf, twist_sub, inf_comm _ (twist θ (F ρ)), len_inf_of_le inf_le_left] at this
    simp [this, freeRk, f.span_eq, ← h.span_eq]
  refine .squeeze fun ε e => ?_
  generalize Rep.jets v E = ρ
  obtain ⟨A, -, a, t, w⟩ := exists_within_near (Y := H ρ) (M := twist θ (F ρ) ⊔ sub (core (H ρ))) (by simp [f.span_eq, h.span_eq]) (by simp) (div_pos e p)
  have le (ρ) := inf_le_inf_right (F ρ) (sub_le_twist (t := t).2 (sub_core_le (H ρ)))
  refine ⟨_, _, (ex g l t).sub ((ex (f.twist θ) (fun _ => le_rfl) t).sub top), ex g l t, fun ρ => ?_, ?_⟩
  · have := between (le ρ) (l ρ) (by within)
    exact ⟨by linarith [this.2], this.1⟩
  · rw [sub_sub_cancel, len_eq_of_le_left (le ρ) _, add_sub_cancel_right]
    refine (length_le_excess (A := A) p.le (le_sup_of_le_right (by gcongr; exact inf_le_right)) ?_).trans (le_trans (mul_le_mul_of_nonneg_left (excess_mono₃ (by simp) le_rfl) p.le) ((lt_div_iff₀' p).1 a).le)
    rw [Hom.map_inf, twist_sub] at w
    grw [inf_right_comm, w, sup_inf_assoc_of_le _ (twist_le _ p.le), sup_comm]
end IsCut
end FilledFibreForms

end SteinbergForms.Filling
