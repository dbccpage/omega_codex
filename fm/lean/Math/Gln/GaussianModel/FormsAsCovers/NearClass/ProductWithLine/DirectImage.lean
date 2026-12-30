import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.InverseImage
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Koszul
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Cone

noncomputable section

namespace FormsAsCovers.Near.Line
open GaussianFoundations.Laurent QuaternionForms Set Filter RamanujanBound Grand Grand.GradedComplexes Tests Tests.Sec FormsAsCovers.Near.Lift
open Grand.Variety (late emb)
open RamanujanBound.Axes
variable {K L P P' : Type} [OpField K] [Algebra ℚ K] [OpField L] {d d' : ℕ} {T : Tower K d P} {T' : Tower K d' P'} {π : P' → P} (h : T.Hom T' π)
  {H : T.space.Convex} {H' : T'.space.Convex} {σ : T'.Ring →+* L} {S : Set GaussianFoundations.Site}

omit [Algebra ℚ K] in
theorem isThick_push {j} (t : IsThick j σ S) : IsThick j (σ.comp h.ring) S where
  countable := t.countable
  subset := t.subset
  const a := (congrArg σ (funext fun n => map_emb_const (h.map n) a)).trans (t.const a)
  smul a b s := (t.smul a b _).trans (congrArg σ (funext fun n => (map_smul (UltraPower.map late (h.map n).hom) _ (s n)).symm))
  lies l := t.lies fun n => (UltraPower.map late (h.map n).hom).lies_iff.2 (l n)
  diffuse v _ l := by
    convert! t.diffuse (fun n => (h.map n).hom (v n)) fun Λ p => (l Λ p).mono fun n l => l.trans (h.excess _ p) using 1
    all_goals exact congrArg σ (funext fun n => map_diag ..)

variable (dom : H.1 ∘ π ∈ Space.under H')

def pullDeg : Space.under H →+ Space.under H' := .mk' (fun g => ⟨g.1 ∘ π, by
  obtain ⟨c, a, b⟩ := g.2
  obtain ⟨e, -, k⟩ := Submodule.smul_mem _ c dom
  exact ⟨e, by convert add_mem k (h.convex a) using 1; ext; simp; ring, by convert add_mem k (h.convex b) using 1; ext; simp⟩⟩) fun _ _ => rfl

def pullNef : (frame T H).nef →+ (frame T' H').nef := ⟨⟨fun g => ⟨pullDeg h dom g, h.convex g.2⟩, rfl⟩, fun _ _ => rfl⟩

theorem exactFor [NeZero d'] (X : Embedded T' H') (p : 0 ≤ H'.1) :
    (X.source p).ExactFor (T.whole.axes H) (h.ring.comp (toFun T H)) (pullNef h dom (frame T H).h) := by
  obtain ⟨Q, x, q, params, eq⟩ := exists_chart_eq T H
  have e i : h.ring.comp (toFun T H) ((T.whole.axes H).x i) = Tower.scalar fun n => pullCen (h.map n) (x n i) := congrArg h.ring (eq i)
  have central i b : Commute (h.ring.comp (toFun T H) ((T.whole.axes H).x i)) b := e i ▸ (Subring.mem_center_iff.1 (Subtype.prop _) b).symm
  have mem i n := (h.map n).mem ((params n).mem i)
  refine ⟨fun i => ⟨_, Filtration.of_mem _ _, toFun_of (e i ▸ (Tower.mem_sec (h.near q)).2 (.of_mem (mem i)))⟩, central, fun i => ?_, fun g => ?_⟩
  · rw [e]
    simpa using X.thick.lies (Z := ∅) (s := Tower.scalar fun n => pullCen (h.map n) (x n i)) fun n => .of_fixed (fixed_of_central (pullCen (h.map n) (x n i)).2)
  obtain ⟨R, u⟩ := g.2
  have near (k : ℕ) := T'.add u (Tower.near_nsmul (h.near q) k)
  have eq (k : ℕ) : T'.Γ id (g + k • pullNef h dom (frame T H).h : (frame T' H').nef) = _ := Tower.Γ_eq (near k)
  have d (c : _ → T'.AmbientModule₃) : kos (T.whole.axes H) (h.ring.comp (toFun T H)) c = Koszul.d (fun i => Tower.scalar fun n => pullCen (h.map n) (x n i)) c :=
    funext fun _ => by simp only [kos_apply, e]; rfl
  simp only [Embedded.source, eq]
  refine X.f.acyclic X.comm (folds _ (RingHom.pi fun n => (emb (UltraPower K late) (T'.X n).Lim).toRingHom) fun _ i => (central i _).symm)
    (fun k => fg_limΓ (near k)) (fun k => eq k ▸ X.sees_Γ _) (fun _ _ k w m => ?_) (fun k i w m => ?_) fun c m z => ?_
  · simpa only [zero_add] using! (Tower.Maps.of_mem (Q := 0) fun n => (T'.X n).const_mem _).smul (near k) m
  · exact (congrArg (· • w ∈ _) (e i)).mpr (Tower.smul_scalar_mem (x := fun n => pullCen (h.map n) (x n i)) (mem i) m)
  · simpa only [d] using! exact_limΓ (fun n => (params n).pull (h.map n) (T.polytope q n) (T'.polytope u n)) m ((d c).symm.trans z)

def push (N : Source (frame T' H') σ S) (a : (frame T' H').nef) (exact : ∀ g, Acyclic (T.whole.axes H) (σ.comp (h.ring.comp (toFun T H)))
    fun k => (N.sec (g + k • pullNef h dom (frame T H).h) : Set (ℕ → L))) : Source (frame T H) (σ.comp h.ring) S where
  sec g := N.sec (pullNef h dom g + a)
  act_mem {g g' _ ξ} m n := by
    obtain ⟨s, k, rfl⟩ := Filtration.exists_of m
    have := N.act_mem (g' := pullNef h dom g' + a) (Filtration.of_mem _ (h.ring s)) n
    rw [show (frame T' H').val _ = h.ring s from toFun_of (by convert! h.mem_sec k using 2; exact add_sub_add_right_eq_sub ..)] at this
    rwa [show (frame T H).val _ = s from toFun_of k]
  exact g := by simpa only [map_add, map_nsmul, add_right_comm _ a] using! exact (pullNef h dom g + a)
  chi := .mk (fun g => N.chi (pullDeg h dom g + a)) fun b => (N.chi.exists_iterate (pullDeg h dom b)).imp fun n z => funext fun g => by
    simpa only [fwdDiff_iter_eq_sum_shift, map_add, map_nsmul, add_right_comm _ a.1, Pi.zero_apply] using congrFun z (pullDeg h dom g + a)
  generators _ := N.generators _
  rank _ := N.rank _
  seen _ := N.seen _

theorem sec_mono (N : Source (frame T' H') σ S) {a b : (frame T' H').nef} (l : a.1.1 ≤ b.1.1) : N.sec a ≤ N.sec b := fun ξ m => by
  have := N.act_mem (g' := b) (Filtration.of_mem _ 1) m
  rwa [show (frame T' H').val _ = 1 from toFun_of (T'.whole.one (sub_nonneg.2 l)), map_one, one_smul] at this

variable (T H) in
structure Pair (W : P → ℝ) where
  L : Type
  [field : OpField L]
  j : UltraPower K late →ₒ L
  σ : T.Ring →+* L
  thick : IsThick j σ homes
  (M₀ M₁ : Source (frame T H) σ homes)
  le (g) : M₁.sec g ≤ M₀.sec g
  killed {g g' : (frame T H).nef} : g.1.1 + W ≤ g'.1.1 → M₀.sec g ≤ M₁.sec g'

attribute [instance] Pair.field

theorem exists_pair [NeZero d'] (p : 0 ≤ H'.1) (big : 0 < T'.vol H') {s : Scale d'} {ν} (slight : IsSlight (frame T' H') s ν) (b₀ : s.b₀ = 0) (pos : 0 < ν point)
    {a b : (frame T' H').nef} {W} (le : b.1.1 ≤ a.1.1) (ge : a.1.1 ≤ W ∘ π + b.1.1) : ∃ M : Pair T H W, ∀ g,
    M.M₀.chi g = ν (.shift (pullDeg h dom g + a) (Lift.exists_vol p).choose) / ν point ∧
      M.M₁.chi g = ν (.shift (pullDeg h dom g + b) (Lift.exists_vol p).choose) / ν point := by
  obtain ⟨X⟩ := nonempty_embedded H'.2.choose_spec big
  let : Algebra ℚ X.L := Variety.algebraAlong ℚ X.j
  obtain ⟨Y⟩ := slight.lifting X.ambient b₀ pos
  let M a := push h dom (Y.M (X.source p)) a (Y.acyclic (exactFor h dom X p))
  have e a g : (M a).chi g = ν (.shift (pullDeg h dom g + a) (X.source p).chi) / ν point := congr($(Y.chi (X.source p)) _).trans (inv_mul_eq_div ..)
  exact ⟨⟨_, _, _, isThick_push h (X.thick_lift Y), M a, M b, 
    fun g => sec_mono (Y.M (X.source p)) (a := pullNef h dom g + b) (b := pullNef h dom g + a) fun x => add_le_add le_rfl (le x),
    fun {g g'} l => sec_mono (Y.M (X.source p)) (a := pullNef h dom g + a) (b := pullNef h dom g' + b) fun x =>
    show g.1.1 (π x) + a.1.1 x ≤ g'.1.1 (π x) + b.1.1 x by have := l (π x); have := ge x; dsimp at *; linarith⟩,
    fun g => ⟨e a g, e b g⟩⟩

end FormsAsCovers.Near.Line
