import Gln.GaussianModel.Varieties.Descent.CyclicTrace
import Gln.GaussianModel.Varieties.Descent.StateOverlap
import Gln.GaussianModel.Varieties.Descent.SpinStates.Defs
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
variable {F F' R α ι ν κ : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] [MulAction Sym α]
  {S : Blocks} {γ : Germs F R} {γ' : Germs F' R} {K : Smoother R S} {v w : Window R S γ.n} {A : Arm γ K v} {E : Extension γ γ'} {Z : RamanujanBound.Variety Qbar} [Embedded Z S]
  {a b l : Frame} {g h k : Sym} {i : ℕ}
local notation "𝕍" => UltraPower R γ'.filter

theorem exists_frame [Nominal α] (x : α) : ∃ a : Frame, a ⫫ x := let ⟨l, _, d⟩ := exists_fresh Unit (a := Empty.elim) nofun x; ⟨_, d (0, ())⟩

theorem smul_congr {x : α} (o : Lies (.range a ∪ .range l) x) (e : g • a = h • a ∧ g • l = h • l) : g • x = h • x := by
  rw [← inv_smul_eq_iff, smul_smul]
  exact o.fixed (by rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩); exacts [h.symm_apply_eq.2 congr($(e.1) n), h.symm_apply_eq.2 congr($(e.2) n)])

theorem keeps_of_inf {X Y : Submodule F F} [Module.Finite F X] [Module.Finite F Y] {B} (k : B ∈ keeping (X ⊓ Y)) (d : Y ⫫ (X, B)) (z : Y = ⊥ → X = ⊥) : B ∈ keeping X := by
  obtain ⟨f, q, d⟩ := exists_projects_apart d
  obtain ⟨e, p⟩ := exists_projects X
  obtain ⟨g, fix, c⟩ := d.symm.exists_copy e
  obtain ⟨(x : g • X = X), -⟩ := Prod.ext_iff.1 fix
  replace p := x ▸ p.smul g
  generalize g • e = e at *
  replace d := (apart_prod.1 d).2
  have := p.mul (k _ (p.inf q c.commute).mem).1
  rw [c.commute.eq, mul_assoc f, mul_assoc f, ← sub_eq_zero, ← mul_sub, ← norm_eq_zero, Apart.rank_mul (c.symm.symm.of₂ d.symm (by simp +contextual [smul_sub]) : _ ⫫ f).symm] at this
  obtain rfl | e := by simpa [sub_eq_zero] using this
  exacts [mem_keeping.2 (by simp [z (by simp [← q.span])]), p.keeping_iff.2 e]

section
variable {N : Type} [OpField N] (φ : F →ₒ N) {X Y : Submodule F F}

def down (Y : Submodule N N) : Submodule F F := F ∙ Classical.epsilon fun e => N ∙ φ e = Y
instance (Y) : Module.Finite F (down φ Y) := by unfold down; infer_instance

variable {φ} in
theorem IsRat.along_down {Y} : IsRat φ Y → along φ.toRingHom (down φ Y) = Y := by
  rintro ⟨Y, _, rfl⟩
  exact along_span.trans (Classical.epsilon_spec ((exists_projects Y).imp fun _ p => (p.along φ.toRingHom).span))

theorem le_of_along [Module.Finite F Y] (l : along φ.toRingHom X ≤ along φ.toRingHom Y) : X ≤ Y := fun _ m => let ⟨_, p⟩ := exists_projects Y
  p.mem_iff.2 (φ.isometry.injective ((map_mul ..).trans ((p.along φ.toRingHom).mul (l (Ideal.mem_map_of_mem _ m)))))

theorem Distributive.down {V : ι → Submodule F F} [_fin : ∀ i, Module.Finite F (V i)] {W} (h : Distributive W) (e : ∀ i, along φ.toRingHom (V i) = W i) : Distributive V := fun S T d => by
  have a : Module.Finite F ↥(S.inf V) ∧ along φ.toRingHom (S.inf V) = S.inf W := by
    rw [S.inf_eq_iInf, S.inf_eq_iInf, iInf_subtype', iInf_subtype', along_iInf]; exact ⟨inferInstance, iInf_congr fun _ => e _⟩
  have := a.1
  have b (V : ι → Submodule F F) : along φ.toRingHom (T.sup V) = T.sup (along φ.toRingHom <| V ·) := T.apply_sup_eq_sup_comp _ (fun _ _ => along_sup) along_bot
  exact le_of_along φ (by simpa only [along_inf, b, a.2, e] using h S T d)
end

namespace State
variable (T : State A E)

def slot (i : ℕ) (g : Sym) : Slot A E where
  g := g
  home := g '' .range T.home
  β := (DistribSMul.toAddMonoidHom _ g).comp (T.α i)
  hom := ⟨by simp [(T.hom i).1], fun a b => by simp [(T.hom i).2 a b]⟩
  spect l := congrArg (g • ·) (T.spect i l)
  lies s l := Set.image_union .. ▸ (T.lies i s l).image g

theorem compatible {i : ι → ℕ} {g : ι → Sym} (d : Pairwise fun x y => g x • A.frame ⫫ g y • A.frame ∧ (g x • T.home ⫫ g y • T.home ∨ g x • T.home = g y • T.home ∧ i x ≠ i y))
    (home : ∀ x y, g x • T.home ⫫ g y • A.frame) [Nonempty S.ι] : Compatible fun x => T.slot (i x) (g x) := by
  have f {g h : Sym} {a b : Frame} (d : g • a ⫫ h • b) : Disjoint (g '' .range a) (h '' .range b) := by rwa [Frame.image_range, Frame.image_range, ← disjoint_frames]
  refine ⟨fun x y n a ma b mb => ?_, fun _ _ n => f (d n).1, (f <| home · ·)⟩
  obtain ⟨d, e | ⟨e, n⟩⟩ := d n
  · exact commute_lies (Slot.lies _ subset_rfl (A.ring_lies ma)) (Slot.lies _ subset_rfl (A.ring_lies mb))
      (.union_left (.union_right (f e) (f (home ..))) (.union_right (f (home ..).symm) (f d)))
  · simpa [slot, mul_smul] using (T.commute (g := (g x)⁻¹ * g y) n (by simp [mul_smul, ← e]) (by simpa [mul_smul] using d.symm.smul (g x)⁻¹) a ma b mb).map
      (MulSemiringAction.toRingHom _ 𝕍 (g x))

def put (a l : Frame) : Sym := Classical.epsilon fun g => g • T.home = a ∧ g • A.frame = l

theorem placement_smul_eq (d : a ⫫ l) : T.put a l • T.home = a ∧ T.put a l • A.frame = l := Classical.epsilon_spec (Frame.exists_perm₂ T.apart d)

abbrev ends (i : ℕ) (a b l : Frame) (k : Fin 2) := T.slot i (T.put (![a, b] k) (piece k l))

theorem piece_apart {x : α} {k} (d : l ⫫ x) : piece k l ⫫ x := d.of fun _ e => congrArg (piece k) e

variable [Nonempty S.ι]

theorem compatible_ends {i : ι → ℕ} (inj : i.Injective) {a : ν → Frame} {l : ι → Frame} (copies : Pairwise (a · ⫫ a ·)) (d : Pairwise (l · ⫫ l ·)) (off : ∀ x k, l x ⫫ a k)
    {p q : ι → ν} (ne : ∀ x, p x ≠ q x) : Compatible (Function.uncurry fun x => T.ends (i x) (a (p x)) (a (q x)) (l x)) := by
  have o x y (j k : Fin 2) : ![a (p x), a (q x)] j ⫫ piece k (l y) := by fin_cases j <;> exact (piece_apart (off ..)).symm
  refine T.compatible (ι := ι × Fin 2) (fun ⟨x, j⟩ ⟨y, k⟩ n => ?_) fun x y => ?_ <;> simp only [T.placement_smul_eq (o ..), o]
  obtain rfl | e := eq_or_ne x y
  · replace n : j ≠ k := by simpa using n
    exact ⟨disjoint_frames.2 (by rw [← zone_one, ← zone_one]; exact zone_disjoint (by simp; omega)),
      .inl (by fin_cases j <;> fin_cases k; exacts [absurd rfl n, copies (ne x), copies (ne x).symm, absurd rfl n])⟩
  have f u v : a u ⫫ a v ∨ a u = a v ∧ i x ≠ i y := (ne_or_eq u v).imp (copies ·) fun h => ⟨congrArg a h, inj.ne e⟩
  exact ⟨piece_apart (piece_apart (d e.symm)).symm, by fin_cases j <;> fin_cases k <;> exact f ..⟩

theorem good (i g) : (T.slot i g).Good ⊤ := ⟨inferInstance, lies_top, fun _ _ => id, fun a x y => by
  simpa only [along_top] using! (T.exact i a x y).along ((T.hom i).valid v.valid fun _ m => le_sup_left (α := Subring _) (v.ops_subset m)) (fun _ _ => id) (MulSemiringAction.toRingHom _ 𝕍 g)⟩

omit [Nonempty S.ι] in
theorem main_eq : (T.slot i g).main = g • (((v.var γ.filter).map (T.α i)).deg K.centre ⊓ kernel (T.α i <| A.g ·)) := by
  simp only [kernel, copy_inf, copy_span, copy_iInf, copy_pre, copy_bot]; rfl

theorem head_eq : (T.slot i g).head = g • (((v.var γ.filter).map (T.α i)).deg K.centre ⊓ kernel (T.α i <| A.g ·) ⊓ along E.ι.toRingHom ((A.m.var γ.filter).deg K.centre)) := by
  rw [copy_inf, ← main_eq, along_span, copy_span, Slot.head, Slot.var_eq _ A.m_sites]; rfl

theorem isRat (i g) : IsRat γ'.emb.toOpHom (T.slot i g).head := T.head_eq ▸ (T.rational i).smul g
theorem smul_head : k • (T.slot i g).head = (T.slot i (k * g)).head := by rw [head_eq, head_eq, mul_smul]

omit [Nonempty S.ι] in
theorem smul_along (Y) : k • along (E.copy (T.slot i g).g) Y = along (E.copy (T.slot i (k * g)).g) Y := by rw [E.along_copy, E.along_copy, smul_smul]; rfl

theorem smul_data : k • (T.slot i g).data ⊤ = (T.slot i (k * g)).data ⊤ := funext fun j => by
  cases j <;> simp only [Pi.smul_apply, Slot.data, top_inf_eq, copy_inf (X := Slot.head _), smul_head, smul_along]

theorem head_congr (e : g • T.home = h • T.home ∧ g • A.frame = h • A.frame) : (T.slot i g).head = (T.slot i h).head := by
  simpa only [smul_head, mul_one] using smul_congr ((T.slot i 1).lies_head.mono (Set.union_subset_union (by simp [slot]) (by simpa [slot] using zone_subset))) e

theorem data_congr (e : g • T.home = h • T.home ∧ g • A.frame = h • A.frame) : (T.slot i g).data ⊤ = (T.slot i h).data ⊤ := by
  simpa only [smul_data, mul_one] using smul_congr ((T.slot i 1).lies_data lies_top (Set.union_subset_union (by simp [slot]) (by simpa [slot] using zone_subset))) e

theorem smul_trial (e : A.Ends w) {W : Problem (S.prod S) F' Unit} (o : W.LiesOn (zone A.frame {4})) (la : l ⫫ a) (lb : l ⫫ b) :
    g • (T.ends i a b l 0).trialPairSubspace w W (T.ends i a b l 1) = (T.ends i (g • a) (g • b) (g • l) 0).trialPairSubspace w W (T.ends i (g • a) (g • b) (g • l) 1) := by
  have f (k : Fin 2) {α : Type} [MulAction Sym α] {x : α} (o : Lies (.range T.home ∪ .range A.frame) x) : g • (T.ends i a b l k).g • x = (T.ends i (g • a) (g • b) (g • l) k).g • x := by
    have f {a : Frame} (d : l ⫫ a) k := (piece_apart (k := k) d).symm
    rw [smul_smul]; refine smul_congr o ?_
    fin_cases k <;> simp [slot, mul_smul, T.placement_smul_eq (f la _), T.placement_smul_eq (f lb _)]
    exacts [(T.placement_smul_eq ((f la 0).smul g)).imp .symm .symm, (T.placement_smul_eq ((f lb 1).smul g)).imp .symm .symm]
  have s g : (T.slot i g).success w = (T.slot i g).g • (T.slot i 1).success w := by rw [copy_inf, smul_along, main_eq, one_smul, ← main_eq, mul_one]; rfl
  have m c : Lies (.range T.home ∪ .range A.frame) (along E.ι.toRingHom (w.mark γ.filter c)) :=
    (((w.lies_mark γ.filter).apply c).mono (e.sites ▸ zone_subset.trans Set.subset_union_right)).of fun _ e => (copy_along E.ι).trans (congrArg _ e)
  have l : Lies (.range T.home ∪ .range A.frame) ((T.slot i 1).success w) := ((T.slot i 1).lies_success e).mono (by simp [slot])
  rw [copy_inf, copy_inf, Slot.trialPairSubspace, meet_map, meet_map, copy_iInf]
  refine congrArg₂ _ (iInf_congr fun c => ?_) (by simp only [s (T.put ..), f _ l])
  simp only [Slot.marks, mark₂, E.along_copy, copy_pre, copy_sup, f _ (m _), ← f 0 (α := F') ((o c c.2 ()).mono (zone_subset.trans Set.subset_union_right))]
  exact congrArg _ (by simp)
end State
end GaussianVarieties.Descent
