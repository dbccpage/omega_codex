import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.ChartSubmodules

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Set
open QuaternionForms (Gauge consts)
open Grand.Variety (ev od)
open FormsAsCovers.Blur.True (IsScalar)
open scoped ENNReal NNReal

variable {R Λ ι : Type} [Sections R] [Ring Λ] {G : Gauge Λ}
open Layer (lin unshared)
variable {k l K : ℕ} {A : Ambient R Λ} {ω t : ℚ} {U U' : Submodule Λ A.V} {x : R}

def padded {M : Type} [Zero M] (x : Fin k → M) (i : Fin K) : M := if h : i < k then x ⟨i, h⟩ else 0

theorem padded_rec {M : Type} [Zero M] {p : M → Prop} {x : Fin k → M} (z : p 0) (h : ∀ i, p (x i)) (i : Fin K) : p (padded x i) := by unfold padded; split_ifs <;> simp [*]

theorem sum_padded (le : k ≤ K) (q : Fin k → R) (ξ : Fin k → A.V) : A.row (padded q : Fin K → _) (padded ξ) = A.row q ξ := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le le; simp [Fin.sum_univ_add, padded]

variable (A ω) in
structure Ambient.Values where
  W : Type
  [group : AddCommGroup W]
  [module : Module Λ W]
  const : consts R →+* Module.End Λ W
  map : A.Γ ω →ₗ[Λ] W
  onto : Function.Surjective map
  comm (x : consts R) (ξ : A.Γ ω) : const x (map ξ) = map ⟨A.act x ξ, A.holds x.2 ω ξ ξ.2⟩

attribute [instance] Ambient.Values.group Ambient.Values.module

variable (A ω) in
structure Ambient.Line where
  {n : ℕ}
  deg : ℚ
  q : Bool → Fin n → R
  mem (j : Bool) (i : Fin n) : q j i ∈ (sections R).sec deg
  U : Submodule Λ (Fin n → A.V)
  le : ∀ ξ ∈ U, ∀ i, ξ i ∈ A.Γ ω
  shut (x : consts R) : Lies unshared x.1 → ∀ ξ ∈ U, (A.act x <| ξ ·) ∈ U

namespace Ambient.Values
variable (V : A.Values ω)

def down (U : Submodule Λ A.V) : Submodule Λ V.W := (U.comap (A.Γ ω).subtype).map V.map

def ker : Submodule Λ A.V := V.map.ker.map (A.Γ ω).subtype

@[gcongr] theorem down_mono (h : U ≤ U') : V.down U ≤ V.down U' := Submodule.map_mono (Submodule.comap_mono h)

theorem down_top : V.down (A.Γ ω) = ⊤ := by simp [down, LinearMap.range_eq_top, V.onto]

theorem down_map (U) : V.down (.map (A.Γ ω).subtype U) = U.map V.map := by rw [down, Submodule.comap_map_eq_of_injective (A.Γ ω).injective_subtype]

theorem exists_map (h : U ≤ A.Γ ω) : ∃ W : Submodule Λ (A.Γ ω), W.map (A.Γ ω).subtype = U := ⟨_, (Submodule.map_comap_subtype ..).trans (inf_eq_right.2 h)⟩

theorem down_iSup {U : ι → _} (h : ∀ i, U i ≤ A.Γ ω) : V.down (⨆ i, U i) = ⨆ i, V.down (U i) := by
  choose W e using (exists_map <| h ·); simp only [← e, ← Submodule.map_iSup, down_map]

theorem down_sup (h : U ≤ A.Γ ω) (k : U' ≤ A.Γ ω) : V.down (U ⊔ U') = V.down U ⊔ V.down U' := by
  obtain ⟨U, rfl⟩ := exists_map h; obtain ⟨U', rfl⟩ := exists_map k; simp only [← Submodule.map_sup, down_map]

theorem down_im (h : U ≤ A.Γ ω) (x : consts R) : (V.down U).map (V.const x) = V.down (A.im x U) := le_antisymm
  (by rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨_, ⟨ξ, m, rfl⟩, (V.comm ..).symm⟩) (by rintro _ ⟨⟨_, _⟩, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨_, ⟨⟨ξ, h m⟩, m, rfl⟩, V.comm ..⟩)

theorem range_const (x) : (V.const x).range = V.down (A.im x (A.Γ ω)) := by rw [← V.down_im le_rfl, down_top, Submodule.map_top]

theorem down_inf {W} (h : U ≤ W) (k : U' ≤ W) (le : V.ker ⊓ W ≤ U') : V.down U ⊓ V.down U' ≤ V.down (U ⊓ U') := by
  rintro _ ⟨⟨ξ, a, rfl⟩, ζ, b, e⟩
  exact ⟨ξ, ⟨a, (U'.sub_mem_iff_left b).1 (le ⟨⟨ξ - ζ, by simp [e], rfl⟩, sub_mem (h a) (k b)⟩)⟩, rfl⟩

theorem len_eq (h : U ≤ A.Γ ω) (k : U' ≤ A.Γ ω) : G (V.down U) (V.down U') = G U (U' ⊔ V.ker) := by
  obtain ⟨U, rfl⟩ := exists_map h; obtain ⟨U', rfl⟩ := exists_map k
  rw [down_map, down_map, ker, ← Submodule.map_sup, G.map_left, G.map_left, Submodule.comap_map_eq, Submodule.comap_map_eq_of_injective (A.Γ ω).injective_subtype]

theorem len_le (h : U ≤ A.Γ ω) (k : U' ≤ A.Γ ω) : G (V.down U) (V.down U') ≤ G U U' := (V.len_eq h k).trans_le (G.anti_right le_sup_left)

variable (K) in
def rel (r : A.Line ω) : Submodule Λ (Fin K → V.W) :=
  (r.U.comap ((A.Γ ω).subtype.compLeft _)).map (.pi (padded fun i => V.map ∘ₗ .proj i))

abbrev joint (r : Fin K → A.Line ω) : Joint R Λ K := ⟨V.W, V.const, (r · |>.deg), fun j i => padded ((r i).q j), fun j i => padded_rec (zero_mem _) ((r i).mem j), (V.rel K <| r ·)⟩

theorem pi_padded (ξ : Fin k → A.Γ ω) (i : Fin K) :
    padded (fun i => V.map ∘ₗ .proj (φ := fun _ => A.Γ ω) i) i ξ = V.map ⟨padded (ξ · |>.1) i, padded_rec (zero_mem _) (ξ · |>.2) i⟩ := by
  unfold padded; split_ifs; exacts [rfl, (map_zero _).symm]

theorem span_eq (r : Fin K → A.Line ω) (j i) (le : (r i).n ≤ K) {z : Fin K → consts R} {x : Fin (r i).n → R} (e : ∀ n : Fin K, ∀ h : n.1 < (r i).n, (z n).1 = x ⟨n, h⟩) :
    (coeffs ((V.joint r).side j) i).map (lin V.const z) = V.down ((r i).U.map (A.row x)) := by
  have shut : coeffs ((V.joint r).side j) i = V.rel K (r i) := le_antisymm (iSup₂_le fun x l => by
    rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
    exact ⟨fun i => ⟨_, A.holds x.2 ω _ (ξ i).2⟩, (r i).shut x l _ m, funext fun n => by by_cases h : n < (r i).n <;> simp [padded, h, V.comm]⟩)
      (le_iSup₂_of_le 1 (.of_fixed smul_one) fun ξ m => ⟨ξ, m, by ext; simp⟩)
  have val (ξ : Fin (r i).n → A.Γ ω) : ∃ ζ : A.Γ ω, ζ = A.row x (ξ ·) ∧ V.map ζ = lin V.const z (LinearMap.pi (padded fun i => V.map ∘ₗ .proj i) ξ) := by
    simp only [Layer.lin_apply, LinearMap.pi_apply, pi_padded, V.comm, ← map_sum]
    refine ⟨_, ?_, rfl⟩
    rw [← sum_padded le, A.row_apply, Submodule.coe_sum]; exact Finset.sum_congr rfl fun n _ => by by_cases h : n < (r i).n <;> simp [padded, h, e]
  rw [shut]; apply le_antisymm
  · rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact (val ξ).imp fun _ h => ⟨⟨_, m, h.1.symm⟩, h.2⟩
  rintro _ ⟨ζ, ⟨ξ, m, e⟩, rfl⟩
  obtain ⟨ζ', a, b⟩ := val fun n => ⟨_, (r i).le ξ m n⟩
  exact ⟨_, ⟨_, by exact m, rfl⟩, b.symm.trans (congrArg _ (Subtype.ext (a.trans e)))⟩

end Ambient.Values

theorem unshared_comm (h : Lies unshared x) (s : R) : Commute x (ev (od (ev s))) :=
  (h.apart (QuaternionForms.lies_move _ (QuaternionForms.lies_move _ (QuaternionForms.lies_move _ (Nominal.lies s)))) (disjoint_compl_left.mono_right (by rintro _ ⟨_, ⟨_, ⟨s, -, rfl⟩, rfl⟩, rfl⟩; exact ⟨s, rfl⟩))).commute

theorem shared_mem {s : R} {a} (m : s ∈ (sections R).sec a) : shared s ∈ (sections R).sec a := Image.move_mem _ (Image.move_mem _ (Image.move_mem _ (Image.move_mem _ m)))

variable (A) in
structure Scheme.Input (X : Scheme R k l) (T : ℚ) extends A.Values X.ω where
  Z : Bool → ℚ → Submodule Λ A.V
  Rel : ℚ → Submodule Λ A.V
  le (j : Bool) : Z j ≤ A.Γ
  holds (j : Bool) (t : ℚ) (x : consts R) : A.Holds (Z j t) x
  shut (t : ℚ) (x : consts R) : Lies unshared x.1 → A.Holds (Rel t) x
  ker_le (j : Bool) : toValues.ker ≤ Z j X.ω
  mem (i : Fin l) : X.row.q i ∈ (sections R).sec (T + X.w)
  den : X.row.σ ∈ (sections R).sec X.w ∧ ∀ t, (X.lifts t).σ ∈ (sections R).sec X.w
  few : ∀ s ∈ X.few, s ∈ (sections R).sec (X.ω - X.e)

inductive Scheme.Index (k : ℕ) (𝓓 : Finset ℚ)
  | eq (r : Fin k) | low (j : Bool) | row (j : Bool) | lift (t : 𝓓) | gens
  deriving Fintype, Nonempty

namespace Scheme.Input
variable {X : Scheme R k l} {T : ℚ} (I : X.Input A T) {𝓓 : Finset ℚ}

abbrev plain (q : Bool → R) (mem : ∀ j, q j ∈ (sections R).sec 0) (le : U ≤ A.Γ ω) (shut : ∀ x : consts R, Lies unshared x.1 → A.Holds U x) : A.Line ω :=
  ⟨0, fun j (_ : Fin 1) => q j, fun j _ => mem j, .pi univ fun _ => U, fun _ m i => le (m i trivial), fun x l _ m i _ => shut x l _ (m i trivial)⟩

variable (X) in
abbrev proportionalRowsLine {l} (r : ProportionalRows R l) {D} (q : Bool → Fin l → R) (mem : ∀ j i, q j i ∈ (sections R).sec D) (den : r.σ ∈ (sections R).sec X.w)
    (shut : ∀ x : consts R, Lies unshared x.1 → A.Holds U x) : A.Line X.ω :=
  ⟨D, q, mem, X.values A r U, by rintro _ ⟨ξ, m, rfl⟩ i; exact A.maps (by rw [sub_sub_cancel]; exact shared_mem den) _ (m.1 i trivial), by
    rintro x l _ ⟨ξ, m, rfl⟩
    exact ⟨(A.act x <| ξ ·), ⟨fun i _ => A.holds x.2 _ _ (m.1 i trivial), by simpa [-map_mul, A.act_mul, (unshared_comm l _).eq] using shut x l _ m.2⟩,
      funext fun _ => by simp [-map_mul, A.act_mul, (unshared_comm l _).eq]⟩⟩

def line : Index k 𝓓 → A.Line X.ω
  | .eq r => ⟨X.eqs.deg r, fun _ => X.eqs.q r, fun _ => X.eqs.mem r, (A.Γ (X.ω - X.eqs.deg' r)).map (.pi fun i => A.act (X.eqs.coeff r i)),
      by rintro _ ⟨ξ, m, rfl⟩ i; exact A.maps (by rw [sub_sub_cancel]; exact Image.move_mem _ (Image.move_mem _ (Image.move_mem _ (X.eqs.mem' r i)))) ξ m,
      by rintro x l _ ⟨ξ, m, rfl⟩; exact ⟨_, A.holds x.2 _ ξ m, funext fun _ => by simp [-map_mul, A.act_mul, Stencil.coeff, (unshared_comm l _).eq]⟩⟩
  | .low j => plain (if · = j then 1 else 0) (fun _ => by split_ifs <;> simp [Graded.one_mem]) (I.le j _) fun x _ => I.holds j _ x
  | .row j => proportionalRowsLine X X.row (D := T + X.w) (if · = j then X.row.q else 0) (fun _ _ => by split_ifs <;> simp [I.mem]) I.den.1 fun x _ => I.holds j (T + X.ω) x
  | .lift t => proportionalRowsLine X (X.lifts t) (D := 0) 0 (by simp) (I.den.2 t) (I.shut t)
  | .gens => plain (U := X.gens A) 0 (by simp) (iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 (A.maps (shared_mem (I.few s m)))) fun x l => by
    rw [Scheme.gens, iSup_subtype']; exact .iSup fun _ => (A.holds x.2 _).im (unshared_comm l _)

structure _root_.FormsAsCovers.Summit.Robustness.Scheme.Size (k l l' : ℕ) (𝓓 : Finset ℚ) where
  K : ℕ
  index : Fin (K + 1) → Index k 𝓓
  onto : index.Surjective
  le : k + l + l' ≤ K

instance (l') : Nonempty (Size k l l' 𝓓) :=
  let ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := Index k 𝓓) (β := Fin (k + l + l' + Fintype.card (Index k 𝓓) + 1)) (by simp; omega)
  ⟨_, _, Function.invFun_surjective j.injective, by omega⟩

variable {l'} (S : Size k l l' 𝓓)

abbrev present : Joint R Λ (S.K + 1) := I.joint (I.line <| S.index ·)

theorem line_le (e : X.l' = l') (i : Index k 𝓓) : (I.line i).n ≤ S.K + 1 := by have := S.le; cases i <;> simp [line] <;> omega

theorem rel_eq (e : X.l' = l') {π : ℚ → ℚ → R → consts R} (zero : ∀ a b, π a b 0 = 0) (j j' t) :
    Layer.rel I.const π (I.present S).deg ((I.present S).q j) (coeffs ((I.present S).side j')) t = I.down (X.rels A π t ⊔ X.rows A π T (I.Z j) t) := by
  refine (iSup_congr fun i => I.span_eq (I.line <| S.index ·) j' i (I.line_le S e _) (x := fun n => (π (t - (I.line (S.index i)).deg) t (od ((I.line (S.index i)).q j n))).1)
    (by simp +contextual [padded])).trans ((I.down_iSup fun i => ?_).symm.trans (congrArg _ ?_))
  · rintro _ ⟨ξ, m, rfl⟩; rw [A.row_apply]; exact sum_mem fun n _ => A.holds (π ..).2 _ _ (Ambient.Line.le _ ξ m n)
  let f (i : Index k 𝓓) := (I.line i).U.map (A.row fun n => (π (t - (I.line i).deg) t (od ((I.line i).q j n))).1)
  have none {n} : A.row (fun _ : Fin n => 0) = 0 := by simp [Ambient.row]
  have eq (r) : f (.eq r) = A.im (X.eqs.row π t r) (A.Γ (X.ω - X.eqs.deg' r)) := (Submodule.map_comp ..).symm.trans (congrArg (Submodule.map · _) (LinearMap.ext fun ξ =>
    (A.row_apply ..).trans (by simp only [Stencil.row, map_sum, LinearMap.sum_apply, map_mul]; rfl)))
  have low (i) : f (.low i) = A.im (π (t - 0) t (od (if j = i then 1 else 0))) (I.Z i X.ω) := by
    have := A.map_row (fun _ : Fin 1 => π (t - 0) t (od (if j = i then 1 else 0))) (I.Z i X.ω)
    rwa [iSup_const] at this
  have row (i) : f (.row i) = (X.values A X.row (I.Z i (T + X.ω))).map (A.row fun n => π (t - (T + X.w)) t (od ((if j = i then X.row.q else 0) n))) := rfl
  refine (S.onto.iSup_comp f).trans (le_antisymm (iSup_le ?_) (sup_le (iSup_le fun r => (eq r).ge.trans (le_iSup ..))
    (sup_le (le_iSup_of_le (.low j) (by simp [low])) (le_iSup_of_le (.row j) (by simp [row])))))
  rintro (r | i | i | t | _)
  · exact (eq r).trans_le (le_sup_of_le_left (le_iSup_of_le r le_rfl))
  · rw [low]; split_ifs with e; exacts [le_sup_of_le_right (le_sup_of_le_left (by simp [e])), by simp [zero]]
  · rw [row]; split_ifs with e; exacts [e ▸ le_sup_of_le_right le_sup_right, by simp [zero, none]]
  all_goals
    exact (congrArg (Submodule.map · _) ((congrArg A.row (funext fun _ => congrArg Subtype.val ((congrArg _ (map_zero od)).trans (zero ..)))).trans none)).trans_le
      ((Submodule.map_zero _).trans_le bot_le)

end Scheme.Input
end FormsAsCovers.Summit.Robustness
