import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Functor
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.RegularModuleOperations

noncomputable section
namespace FormsAsCovers.Near.Lift
open GaussianFoundations.Laurent QuaternionForms Submodule RamanujanBound RamanujanBound.Axes CategoryTheory Sheaf Grand
open Grand.Lift (Induces Carrier Stable rowOn rowOn_compLeft across moduleProduct Step Values)
open GaussianFoundations.TestsBoundedBy (odd)
open LinearMap (range)
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K R : Type} [OpField K] [Ring R] [BigLength R] (𝕍 : Ambient 𝔽 K) (F : Finset ℕ)

structure Place (F : Finset ℕ) where
  N : Source 𝔽 𝕍.σ (.range odd)
  π : ℕ → K
  z : ℝ
  lies (i) : Lies (.range odd) (π i)
  comm (a i) : π i * 𝕍.σ a = 𝕍.σ a * π i

variable {𝕍 F} in
structure Onto (a d : Place 𝕍 F) (y : K) : Prop where
  lies : Lies (.range odd) y
  comm (b) : Commute y (𝕍.σ b)
  out : ∃ (x : K) (c : Source 𝔽 𝕍.σ (.range odd)), (∀ b, Commute x (𝕍.σ b)) ∧ (∀ i, d.π i * x = y * a.π i) ∧
    ∀ g, c.sec g = a.N.sec g ⊓ (each x).ker ∧ d.N.sec g = (a.N.sec g).map (each x)

variable {𝕍 F} in
inductive Slot (𝒯 : Set (Place 𝕍 F))
  | zero
  | sub (t : 𝒯)
  | ker (a d : 𝒯) (y : K) : Onto a.1 d.1 y → Slot 𝒯

variable {𝕍 F} in
@[simp] def Slot.z {𝒯 : Set (Place 𝕍 F)} : Slot 𝒯 → ℝ
  | zero => 0
  | sub t => t.1.z
  | ker a d _ _ => a.1.z - d.1.z

variable {𝕍 F} in
inductive Rule (𝒯 : Set (Place 𝕍 F)) : K → Slot 𝒯 → Slot 𝒯 → Slot 𝒯 → Slot 𝒯 → Prop
  | act {x y : K} (a b : 𝒯) : x ∈ across (.range 𝕍.σ) (.range odd) → (∀ i, b.1.π i * x = y * a.1.π i) →
    (∀ g, ∀ ξ ∈ a.1.N.sec g, x • ξ ∈ b.1.N.sec g) → Rule 𝒯 y (.sub a) (.sub b) (.sub a) (.sub b)
  | onto {y : K} (a d : 𝒯) (o : Onto a.1 d.1 y) : Rule 𝒯 y (.sub a) .zero (.ker a d y o) (.sub d)

variable {F} {β : 𝔽.nef} {ν : PolyFun G →ₗ[ℝ] ℝ}

def Ambient.hom (M M' : Carrier K R) (f : M.V →ₗ[R] M'.V) (c : ∀ a v, f (M.φ (𝕍.σ a) v) = M'.φ (𝕍.σ a) (f v)) {X Y} (x : Stable _ X) (y : Stable _ Y)
    (l : ∀ v ∈ X, f v ∈ Y) : 𝕍.points M x ⟶ 𝕍.points M' y := ⟨f, c, fun _ => l⟩

def Ambient.incl (M : Carrier K R) {X Y} (x : Stable _ X) (y : Stable _ Y) (l : X ≤ Y) : 𝕍.points M x ⟶ 𝕍.points M y := ⟨.id, fun _ _ => rfl, fun _ => l⟩

structure Has (𝒮 : Set (Sheaf 𝔽 R)) (M : Carrier K R) : Prop where
  sheaf (N) : Source.sheaf 𝕍 N M ∈ 𝒮
  points {X} (x : Stable _ X) : 𝕍.points M x ∈ 𝒮

variable {𝕍}

theorem rowOn_diag {V : Type} [AddCommGroup V] [Module R V] (φ : K →+* Module.End R V) {π π' : ℕ → K} {x y} (h : ∀ i, π' i * x = y * π i) (v) :
    rowOn φ F π' (diag φ x v) = φ y (rowOn φ F π v) := by
  simp only [Grand.Lift.rowOn_apply, diag_apply, map_sum, ← Module.End.mul_apply, ← map_mul, h]

def Place.row (t : Place 𝕍 F) (M : Carrier K R) : t.N.sheaf 𝕍 M ⟶ 𝕍.points M .top :=
  ⟨rowOn M.φ F t.π, fun a => rowOn_diag _ (t.comm a), fun _ _ _ => trivial⟩

namespace Has
variable {𝒮 : Set (Sheaf 𝔽 R)} {M : Carrier K R} (h : Has 𝕍 𝒮 M) (H : Sections (Subtype.val : 𝒮 → _) ν β) {X Y : Submodule R M.V}
  (f : Subring.centralizer (M.φ '' .range 𝕍.σ))

abbrev pt (x : Stable (M.φ '' .range 𝕍.σ) X) : 𝒮 := ⟨_, h.points x⟩

abbrev sh (t : Place 𝕍 F) : 𝒮 := ⟨_, h.sheaf t.N⟩

theorem comm (a v) : f.1 (M.φ (𝕍.σ a) v) = M.φ (𝕍.σ a) (f.1 v) := congr($(f.2 _ ⟨_, ⟨a, rfl⟩, rfl⟩) v).symm

def top : 𝕍.points M .top ⟶ 𝕍.points M .top := 𝕍.hom M M f.1 (comm f) _ _ fun _ _ => trivial

def sub (x : Stable (M.φ '' .range 𝕍.σ) X) : Submodule H.R' (H.obj (h.pt .top)) := H.im _ (h.pt x) (𝕍.incl M x .top le_top)

def op : Subring.centralizer (M.φ '' .range 𝕍.σ) →+* Module.End H.R' (H.obj (h.pt .top)) :=
  .mk' ⟨⟨fun f => H.map (h.pt .top) (h.pt .top) (top f), LinearMap.ext (H.map_id _)⟩, fun f g => LinearMap.ext fun x =>
    (H.map_comp (i := h.pt .top) (j := h.pt .top) (k := h.pt .top) (f := top g) (g := top f) (fun _ => rfl) x).symm⟩
    fun f g => map_add (H.map (h.pt .top) (h.pt .top)) (top f) (top g)

def Z (t : Place 𝕍 F) : Submodule H.R' (H.obj (h.pt .top)) := H.im _ (h.sh t) (t.row M)

theorem exact (x : Stable _ X) (y : Stable _ Y) :
    Induces (h.op H f) (h.sub H x) (h.sub H y) (h.sub H (x.inf (y.comap f.2))) (h.sub H ((x.map f.2).sup y)) := by
  have a := x.inf (y.comap f.2)
  have b := (x.map f.2).sup y
  refine H.induces (h.pt .top) (h.pt x) (h.pt y) (h.pt a) (h.pt b) (f := top f) (𝕍.incl M a x inf_le_left) (𝕍.hom M M f.1 (comm f) a y fun _ m => m.2)
    (𝕍.hom M M f.1 (comm f) x b fun v m => mem_sup_left ⟨v, m, rfl⟩) (𝕍.incl M y b le_sup_right) (fun _ _ => id) ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
    (fun _ _ => id) fun _ => ⟨fun v m w n (e : f.1 v = w) => ⟨v, ⟨m, mem_comap.2 (e ▸ n)⟩, rfl, e⟩, fun w m => ?_⟩
  obtain ⟨_, ⟨u, p, rfl⟩, v, q, e⟩ := mem_sup.1 m
  exact ⟨u, p, v, q, e⟩

def HasExpectedLiftRank (t : Place 𝕍 F) : Prop := (moduleLength H.R' (h.Z H t)).toReal = (moduleLength R M.V).toReal * t.z

theorem fair_of_injective_on_sec {t : Place 𝕍 F} (inj : ∀ ξ ∈ t.N.sec β, ∑ i ∈ F, t.π i * ξ i = 0 → ξ = 0) (e : t.z = ν t.N.chi) : h.HasExpectedLiftRank H t :=
  (H.len_im _ _ (t.N.rowOn_inj inj)).trans (e ▸ ν.map_smul ..)

theorem stable (t : Place 𝕍 F) (c : ∀ x, Commute (M.φ x) f.1) : ∀ v ∈ h.Z H t, h.op H f v ∈ h.Z H t :=
  have k x v : f.1 (M.φ x v) = M.φ x (f.1 v) := congr($(c x) v).symm
  H.map_mem (h.pt .top) (h.sh t) (h.sh t) (f := top f) (t.N.hom 𝕍 M M f.1 k) (rowOn_compLeft M M f.1 k t.π)

variable {a d : Place 𝕍 F} {y : K} (o : Onto a d y)

variable (M) in
abbrev _root_.FormsAsCovers.Near.Lift.Onto.op : Subring.centralizer (M.φ '' .range 𝕍.σ) := ⟨M.φ y, by rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩; exact (o.comm b).symm.map M.φ⟩

theorem map_Z : (h.Z H a).map (h.op H (o.op M)) = h.Z H d := by
  obtain ⟨x, c, comm, e, k⟩ := o.out
  obtain ⟨u, s⟩ := a.N.short_times 𝕍 M comm k
  exact H.map_im (h.pt .top) (h.sh a) ⟨_, h.sheaf c⟩ (h.sh d) (f := top (o.op M)) s (rowOn_diag _ e)

section
variable {M' : Carrier K R} (h' : Has 𝕍 𝒮 M') (i : M.V →ₗ[R] M'.V) (c : ∀ x v, i (M.φ x v) = M'.φ x (i v))

def push : H.obj (h.pt .top) →ₗ[H.R'] H.obj (h'.pt .top) := H.map (h.pt .top) (h'.pt .top) (𝕍.hom M M' i (fun _ => c _) .top .top fun _ _ => trivial)

theorem push_row (t : Place 𝕍 F) (w) : h.push H h' i c (H.map (h.sh t) (h.pt .top) (t.row M) w) =
    H.map (h'.sh t) (h'.pt .top) (t.row M') (H.map (h.sh t) (h'.sh t) (t.N.hom 𝕍 M M' i c) w) :=
  H.map_square (i := h.sh t) (j := h.pt .top) (k := h'.sh t) (l := h'.pt .top) _ _ _ _ (fun v => (rowOn_compLeft M M' i c t.π v).symm) w

theorem push_op (w) : h.push H h' i c (h.op H (o.op M) w) = h'.op H (o.op M') (h.push H h' i c w) :=
  H.map_square (i := h.pt .top) (j := h.pt .top) (k := h'.pt .top) (l := h'.pt .top) (top (o.op M)) _ _ (top (o.op M')) (c y) w

end

def slot {𝒯 : Set (Place 𝕍 F)} : Slot 𝒯 → Submodule H.R' (H.obj (h.pt .top))
  | .zero => ⊥
  | .sub t => h.Z H t.1
  | .ker a _ _ o => h.Z H a.1 ⊓ (h.op H (o.op M)).ker

theorem free {𝒯 : Set (Place 𝕍 F)} (x : Stable (.range M.φ) X)
    (h' : Has 𝕍 𝒮 (M.sub x)) (h'' : Has 𝕍 𝒮 (M.quot x))
    (fair : ∀ t ∈ 𝒯, h.HasExpectedLiftRank H t) (obj77 : ∀ t ∈ 𝒯, h'.HasExpectedLiftRank H t) (obj78 : ∀ t ∈ 𝒯, h''.HasExpectedLiftRank H t) (s : Slot 𝒯) :
    (moduleLength H.R' ↥(h.slot H s ⊓ h.sub H (x.mono (Set.image_subset_range ..)))).toReal = (moduleLength R X).toReal * s.z := by
  have fin := H.finite (h.pt .top)
  have x' := x.mono (Set.image_subset_range M.φ (.range 𝕍.σ))
  have split {W : Type} [AddCommGroup W] [Module H.R' W] (g : H.obj (h.pt .top) →ₗ[H.R'] W) (P) :
      (moduleLength H.R' ↥(P ⊓ g.ker)).toReal = (moduleLength H.R' P).toReal - (moduleLength H.R' (P.map g)).toReal := by
    have e := Grand.Lift.moduleLength_ker_add_map g P
    have n := ENNReal.add_ne_top.1 (e.trans_ne (ne_top_of_le_ne_top fin (moduleLength_submodule_le P)))
    rw [← e, ENNReal.toReal_add n.1 n.2]; ring
  have ker : h.sub H x' = (h.push H h'' X.mkQ fun _ _ => rfl).ker := by
    have short : Filtered.Short (𝕍.incl M x' .top le_top) (𝕍.hom M (M.quot x) X.mkQ (fun _ _ => rfl) .top .top fun _ _ => trivial) :=
      ⟨fun _ _ => (Quotient.mk_eq_zero X).2, fun _ _ _ => id, fun _ v _ z => ⟨v, (Quotient.mk_eq_zero X).1 z, rfl⟩,
        fun _ v _ => (X.mkQ_surjective v).imp fun _ e => ⟨trivial, e⟩⟩
    exact (LinearMap.exact_iff.1 (H.exact (h.pt x') (h.pt .top) (h''.pt .top) short)).symm
  have sub t (m : t ∈ 𝒯) : (moduleLength H.R' ↥(h.Z H t ⊓ h.sub H x')).toReal = (moduleLength R X).toReal * t.z := by
    have e : (h.Z H t).map (h.push H h'' X.mkQ fun _ _ => rfl) = h''.Z H t := by
      refine le_antisymm (map_le_iff_le_comap.2 fun _ ⟨w, e⟩ => ⟨_, e ▸ (push_row ..).symm⟩) ?_
      rintro _ ⟨w, rfl⟩
      obtain ⟨w, rfl⟩ := H.onto (h'.sh t) (h.sh t) (h''.sh t) (t.N.short 𝕍 M x) w
      exact ⟨_, ⟨w, rfl⟩, push_row ..⟩
    have k := Grand.Lift.moduleLength_ker_add_map X.mkQ ⊤
    rw [ker_mkQ, top_inf_eq, Submodule.map_top, range_mkQ, moduleLength_top, moduleLength_top] at k
    rw [ker, split, e, fair t m, obj78 t m, ← k, ENNReal.toReal_add (M.sub x).fin (M.quot x).fin]; ring
  obtain _ | t | ⟨a, d, y, o⟩ := s
  · rw [slot, bot_inf_eq]; simp
  · exact sub _ t.2
  rw [slot, inf_right_comm, split, sub _ a.2, Slot.z, mul_sub, sub_right_inj]
  have mono {P Q : Submodule H.R' (H.obj (h.pt .top))} (l : P ≤ Q) := ENNReal.toReal_mono (ne_top_of_le_ne_top fin (moduleLength_submodule_le Q)) (moduleLength_mono l)
  refine le_antisymm ((mono (le_inf ((map_mono inf_le_left).trans (h.map_Z H o).le) ((map_mono inf_le_right).trans (map_le_iff_le_comap.2 ?_)))).trans (sub _ d.2).le)
    (le_of_eq_of_le ?_ (mono (P := (h'.Z H d.1).map (h'.push H h X.subtype fun _ _ => rfl)) ?_))
  · exact H.map_mem (h.pt .top) (h.pt x') (h.pt x') (f := top _) (𝕍.hom M M _ (comm (o.op M)) x' x' (x _ ⟨y, rfl⟩)) fun _ => rfl
  · exact (obj77 _ d.2).symm.trans (congrArg _ (moduleLength_congr (equivMapOfInjective _ (H.inj (h'.pt .top) (h.pt .top) fun _ _ e => Subtype.ext e) _)))
  rw [← h'.map_Z H o]
  rintro _ ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, rfl⟩
  exact ⟨_, ⟨⟨_, (push_row ..).symm⟩, _, H.map_comp (i := h'.pt .top) (j := h.pt x') (k := h.pt .top)
    (f := 𝕍.hom (M.sub x) M X.subtype (fun _ _ => rfl) .top x' fun v _ => v.2) (fun _ => rfl) _⟩, (push_op ..).symm⟩

theorem rule {𝒯 : Set (Place 𝕍 F)} (ψ : K →+* Module.End R M.V) (same : ∀ x, Lies (.range odd) x → ψ x = M.φ x)
    (cross : ∀ x y, Grand.Lift.Across (.range odd) x y → Commute (ψ x) (M.φ y)) {y a b c d} (q : Rule 𝒯 y a b c d) (k : f.1 = ψ y) :
    Induces (h.op H f) (h.slot H a) (h.slot H b) (h.slot H c) (h.slot H d) := by
  obtain @⟨x, _, ⟨a, _⟩, ⟨b, _⟩, m, e, l⟩ | ⟨a, d, o⟩ := q
  · have := H.map_mem (h.pt .top) (h.sh a) (h.sh b) (p := a.row M) (q := b.row M) (f := top f) ⟨diag ψ x,
      fun r (v : ℕ → M.V) => funext fun i => congr($(cross _ _ (m _ ⟨r, rfl⟩)) (v i)),
      fun g _ n => (b.N.tensor_sec_congr same g).le (diag_mem (l g) ((a.N.tensor_sec_congr same g).ge n))⟩
      fun v : ℕ → M.V => show rowOn M.φ F b.π (diag ψ x v) = f.1 (rowOn M.φ F a.π v) by
        simpa only [k, rowOn, same _ (Place.lies ..)] using rowOn_diag ψ (F := F) e v
    exact ⟨inf_eq_left.2 this, sup_eq_right.2 (map_le_iff_le_comap.2 this)⟩
  obtain rfl : f = o.op M := Subtype.ext (k.trans (same _ o.lies))
  exact ⟨rfl, (sup_bot_eq _).trans (h.map_Z H o)⟩

end Has

variable (𝕍 ν β) in
def Realised (P : ∀ ⦃R : Type⦄ [Ring R] [BigLength R] ⦃𝒮 : Set (Sheaf 𝔽 R)⦄ ⦃M⦄, Has 𝕍 𝒮 M → Sections (Subtype.val : 𝒮 → _) ν β → Prop) : Prop :=
  ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] {I : Type} (C : I → Carrier K R), ∃ 𝒮 H, ∀ i, ∃ h : Has 𝕍 𝒮 (C i), P h H

variable (𝕍) in
theorem exists_has {I : Type} (C : I → Carrier K R) : ∃ (J : Type) (E : J → Sheaf 𝔽 R), ∀ i, Has 𝕍 (.range E) (C i) :=
  ⟨Σ i, Source 𝔽 𝕍.σ (.range odd) ⊕ Subtype (Stable ((C i).φ '' .range 𝕍.σ)), fun i => i.2.elim (·.sheaf 𝕍 (C i.1)) fun x => 𝕍.points (C i.1) x.2,
    fun i => ⟨fun N => ⟨⟨i, .inl N⟩, rfl⟩, fun x => ⟨⟨i, .inr ⟨_, x⟩⟩, rfl⟩⟩⟩

theorem Realised.step {𝒯 : Set (Place 𝕍 F)} (real : Realised 𝕍 β ν fun _ _ _ _ _ h H => ∀ t ∈ 𝒯, h.HasExpectedLiftRank H t) (pos : 0 < ν point) (W : Values) (ψ : K →+* W.End) :
    Nonempty (Step (.range 𝕍.σ) (.range odd) (Slot.z · / ν point) (Rule 𝒯) W ψ) := by
  classical
  let M : Carrier K W.R := ⟨W.V, ψ, W.fin⟩
  obtain ⟨𝒮, H, ⟨h, fair⟩, k⟩ : ∃ (𝒮 : Set (Sheaf 𝔽 W.R)) (H : Sections _ ν β), (∃ h : Has 𝕍 𝒮 M, ∀ t ∈ 𝒯, h.HasExpectedLiftRank H t) ∧
      ∀ {X} (x : Stable _ X), (∃ h : Has 𝕍 𝒮 (M.sub x), ∀ t ∈ 𝒯, h.HasExpectedLiftRank H t) ∧ ∃ h : Has 𝕍 𝒮 (M.quot x), ∀ t ∈ 𝒯, h.HasExpectedLiftRank H t := by
    obtain ⟨𝒮, H, b⟩ := real _ fun i : Option (Subtype (Stable (.range ψ)) ⊕ Subtype (Stable (.range ψ))) => i.elim M (Sum.elim (M.sub ·.2) (M.quot ·.2))
    exact ⟨𝒮, H, b none, fun x => ⟨b (some (.inl ⟨_, x⟩)), b (some (.inr ⟨_, x⟩))⟩⟩
  have len : (moduleLength H.R' (H.obj (h.pt .top))).toReal = (moduleLength W.R W.V).toReal * ν point :=
    (H.len _).trans ((ν.map_smul ..).trans (congrArg (ENNReal.toReal · * ν point) moduleLength_top))
  let W' : Values := { R := H.R', V := H.obj (h.pt .top), pos := len ▸ mul_pos W.pos pos }
  refine ⟨{
    next := W'
    sub X := if x : Stable (ψ '' .range 𝕍.σ) X then h.sub H x else ⊥
    op := h.op H
    Z := h.slot H
    sub_top := (dite_eq_left Stable.top).trans (top_unique fun x _ => ⟨x, H.map_id _ x⟩)
    sub_bot := (dite_eq_left Stable.bot).trans (bot_unique ?_)
    rel_sub {X} x := ?_
    exact f X Y x y := ?_
    free s X x := ?_
    stable t f c := ?_
    rule ψ' y a b c d f same cross := h.rule H f ψ' same cross }⟩
  · rintro _ ⟨x, rfl⟩
    rw [show x = 0 from H.inj (h.pt .bot) (h.pt .top) (f := 0) (fun _ m _ => m) (by simp)]; exact map_zero _
  · rw [dite_eq_left x]
    exact congr($((H.len_im (h.pt .top) (h.pt x) (p := 𝕍.incl M x .top le_top) fun _ _ => id).trans (ν.map_smul ..)) / $len).trans (mul_div_mul_right _ _ pos.ne')
  · rw [dite_eq_left x, dite_eq_left y, dite_eq_left (x.inf (y.comap f.2)), dite_eq_left ((x.map f.2).sup y)]; exact h.exact H f x y
  · rw [dite_eq_left (x.mono (Set.image_subset_range ..))]
    exact congr($(h.free H x (k x).1.1 (k x).2.1 fair (k x).1.2 (k x).2.2 s) / $len).trans ((mul_div_mul_comm ..).trans (mul_comm ..))
  obtain _ | t | ⟨a, d, y, o⟩ := t
  · simp [Has.slot]
  · exact h.stable H f t.1 c
  · have : Commute (h.op H (o.op M)) (h.op H f) := (show Commute (o.op M) f from Subtype.ext (c y)).map _
    exact fun v m => ⟨h.stable H f a.1 c v m.1, congr($this v).trans ((congrArg (h.op H f) m.2).trans (map_zero _))⟩

end FormsAsCovers.Near.Lift
