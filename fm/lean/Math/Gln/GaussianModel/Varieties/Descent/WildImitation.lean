import Gln.GaussianModel.Varieties.Descent.WildModules
import Gln.GaussianModel.Varieties.Descent.WildSquare
import Gln.GaussianModel.Varieties.Descent.SpinStates.Main
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
variable {F F' R ι κ ν : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] [RamanujanBound.IsHard (lin R)] [AlgClosed R] {S : Blocks}
  {γ : Germs F R} {γ' : Germs F' R} {K : Smoother R S} {v : Window R S γ.n} {A : Arm γ K v} {Z : RamanujanBound.Variety Qbar} [Embedded Z S]
local notation "𝕌" => UltraPower R γ.filter
local notation "𝕍" => UltraPower R γ.sat.filter

abbrev beside (V V' : Problem S F Unit) : Problem (S.prod S) F Unit := Prod.map (·.inl S) id '' V ∪ Prod.map (·.inr S) id '' V'

variable (γ Z) in
abbrev twisted (b : ℕ) (V : Problem S F Unit) := Λ.line Z γ (fun _ => b) * γ.cl Z V

variable (Z) in
def Counts (φ : γ.Hom γ') (a₀ a₁ b : ℕ) (V : Problem S F Unit) : Prop := γ'.RegularFrom a₁ (V.map φ.emb) ∧ Meets (V.map φ.emb) a₀ b Z (Λ.cast γ γ' (twisted γ Z b V))

omit [RamanujanBound.IsHard (lin R)] [AlgClosed R] in
theorem liesOn_hom (φ : γ.Hom γ') {V : Problem S F Unit} {T} (l : V.LiesOn T) : (V.map φ.emb).LiesOn T := Set.forall_mem_image.2 fun c m a => φ.emb.lies_iff.2 (l c m a)

omit [RamanujanBound.IsHard (lin R)] [AlgClosed R] in
theorem emb_sat (c : F) : γ.sat.emb (γ.toSat.emb c) = (Extension.ofHom γ.toSat).ι (γ.emb c) := γ.toSat.comm c

variable [Nonempty S.ι] [RamanujanBound.IsHard (lin F)] [γ.HasSections] [Fintype κ] {T : RationalSpanningFamily κ A (.ofHom γ.toSat) Z} {M : State A (.ofHom γ.toSat)} {r : ℝ} {h : Sym} {H : Set GaussianFoundations.Site}
  {X : Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)} {Y Y' : ι → Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)}

variable (T Y) in
structure Single (V : Problem S F Unit) : Prop where
  countable : V.Countable
  lies : V.LiesOn (zone A.frame {4})
  wild : Counts Z γ.toAll T.a₀ T.a₁ T.b V
  tame : Counts Z γ.toSat T.a₀ T.a₁ T.b V
  mem : ∃ n, Y n = A.goal T.w γ.emb V

variable (T Y' h) in
structure Double (W : Problem (S.prod S) F Unit) : Prop where
  lies : W.LiesOn (zone A.frame {4} ∪ h '' zone A.frame {4})
  wild : Counts (Z.prod Z) γ.toAll T.a₀ T.a₁ T.b W
  tame : Counts (Z.prod Z) γ.toSat T.a₀ T.a₁ T.b W
  mem : ∃ n, Y' n = A.goal₂ T.w γ.emb h W

omit [RamanujanBound.IsHard (lin R)] [AlgClosed R] [γ.HasSections] in
theorem State.compatible_one (i g) : Compatible fun _ : Unit => M.slot i g := M.compatible Subsingleton.pairwise fun _ _ => M.apart.smul g

namespace State.Imitates
variable (I : M.Imitates r X h Y Y') (f : A.Fits H X) {x : Λ Z γ} (c : HasClass γ.all Z (K.a + K.centre) dual ((f.slot 1).data ((1 : Sym) • X)) (Λ.cast γ γ.all x))
  {V : Problem S F Unit} {W : Problem (S.prod S) F Unit}
local notation "𝔼₀" => Extension.ofHom γ.toSat

private theorem meet_eq (s : Slot A 𝔼₀) : meet (s.marks T.w) γ.sat.emb ((V.map γ.toSat.emb).map (s.g • ·)) = along ((𝔼₀).copy s.g) (meet (T.w.mark γ.filter) γ.emb V) := by
  rw [meet_map, meet_map, along_meet]; simp only [Extension.copy_apply, ← emb_sat]; exact iInf_congr fun _ => congrArg _ (by simp)

private theorem onto (k : Single T Y V) : ∃ φ : Option (Fin K.size) → 𝕌, (∀ p, φ p ∈ A.ring ∧ φ p ∈ A.head ⊓ A.goal T.w γ.emb V) ∧
    ∀ i g X, (M.slot i g).Good X → X ⊓ (M.slot i g).solutionMeet T.w (V.map γ.toSat.emb) ≤ ⨆ p, img X (g • M.α i (φ p)) :=
  (T.ends.exists_onto (E := 𝔼₀) _ (lies_meet (γ' := γ) k.countable (T.ends.lies_mark ·) fun c m a => (k.lies c m a).mono zone_mono)).imp fun _ => .imp_right fun l i g X good => by
    have := (M.compatible_one i g).isTrial T.ends T.low k.tame.1 (liesOn_hom _ k.lies)
    rw [Slot.solutionMeet]; rw [meet_eq] at this ⊢; exact l _ X this good

include c

private theorem wild (k : Single T Y V) : T.w.C * rdim 𝕌 ↥(X ⊓ A.head ⊓ A.goal T.w γ.emb V) = Λ.dot x (twisted γ Z T.b V) := by
  rw [← γ.toAll.cast_dot, ← f.dim T.ends T.deg c k.wild.2 T.le (liesOn_hom _ k.lies), Arm.goal, Arm.goal, meet_map]; rfl

include I

theorem one (i) : ∃ p, HasClass γ.sat Z (K.a + K.centre) dual ((M.slot i 1).data ⊤) p ∧
    ∀ V, Single T Y V → Λ.dot p (Λ.cast γ γ.sat (twisted γ Z T.b V)) = r * Λ.dot x (twisted γ Z T.b V) := by
  obtain ⟨p, cl⟩ := (M.compatible_one i 1).exists_class Z (M.good ..) (Y := ⊤) (o := 1) ⟨trivial, by simp⟩ (lying _ _).one_mem (one_mem _)
    (Slot.isRat_data _ T.extend (.inf (.inf .top .top) (M.isRat ..)))
  rw [inf_top_eq] at cl
  refine ⟨p, cl, fun V k => ?_⟩
  obtain ⟨n, e⟩ := k.mem
  obtain ⟨φ, mem, le⟩ := onto (M := M) k
  rw [← wild f c k, ← (M.compatible_one i 1).dim T.ends T.deg lies_top (cl.mono T.le) k.tame.2 (liesOn_hom _ k.lies), mul_left_comm, ← e]
  refine congrArg _ (le_antisymm ((dim_mono ((le i 1 ⊤ (M.good ..)).trans (by simp only [img_top, one_smul, le_rfl]))).trans (I.upper i n φ (e ▸ mem))) ((I.lower i n).trans (dim_mono ?_)))
  rw [top_inf_eq, Slot.solutionMeet, meet_eq, Slot.success, M.main_eq, Extension.along_copy, Extension.along_copy, show (M.slot i 1).g = 1 from rfl, one_smul, one_smul, one_smul, e, Arm.goal, along_inf]
  exact (inf_left_comm ..).le

variable (d : Disjoint (H ∪ .range A.frame) (h '' (H ∪ .range A.frame))) (box : ∀ {m m' x x'}, m ⫫ m' → HasClass γ.all Z (K.a + K.centre) dual m x →
  HasClass γ.all Z (K.a + K.centre) dual m' x' → HasClass γ.all (Z.prod Z) T.a₀ dual₂ (Sum.elim m m') (Λ.box x x'))
include d box

set_option maxHeartbeats 800000 in
theorem two {i j g} (n : i ≠ j) (home : g • M.home = M.home) (frame : (g : Sym) • A.frame = h • A.frame) :
    ∃ P, HasClass γ.sat (Z.prod Z) T.a₀ dual₂ (Sum.elim ((M.slot i 1).data ⊤) ((M.slot j g).data ⊤)) P ∧ ∀ W, Double T h Y' W →
      r ^ 2 * Λ.dot (Λ.box x x) (twisted γ _ T.b W) ≤ Λ.dot P (Λ.cast γ γ.sat (twisted γ _ T.b W)) ∧ ∀ V V', Single T Y V → Single T Y V' → W = beside V (V'.map (h • ·)) →
        Λ.dot P (Λ.cast γ γ.sat (twisted γ _ T.b W)) ≤ r * Λ.dot x (twisted γ Z T.b V) * (r * Λ.dot x (twisted γ Z T.b V')) := by
  have ap : A.frame ⫫ h • A.frame := disjoint_frames.2 (Frame.image_range ▸ d.mono le_sup_right (Set.image_mono Set.subset_union_right))
  have two : Compatible fun k => M.slot (![i, j] k) (![1, g] k) := M.compatible (by simp [Pairwise, home, frame, ap, ap.symm, n, n.symm]) (by simp [home, frame, M.apart, I.apart])
  obtain ⟨P, cl⟩ := two.exists_class₂ Z (fun _ => M.good ..) fun _ => Slot.isRat_data _ T.extend (.inf .top (M.isRat ..))
  refine ⟨P, cl.mono T.le, fun W k => ?_⟩
  have same {α : Type} [MulAction Sym α] {x : α} {z} (l : Lies (zone A.frame z) x) : g • x = h • x := smul_congr (l.mono (zone_subset.trans Set.subset_union_left)) ⟨frame, frame⟩
  have left {Y} : along ((𝔼₀).copy 1) Y = along (𝔼₀).ι.toRingHom Y := by rw [Extension.along_copy, one_smul]
  have right {Y : Submodule 𝕌 𝕌} {z} (l : Lies (zone A.frame z) Y) : along ((𝔼₀).copy g) Y = along (𝔼₀).ι.toRingHom (h • Y) := by rw [Extension.along_copy, copy_along, same l]
  have dim : T.w.C ^ 2 * rdim 𝕍 ↥(⊤ ⊓ ⊤ ⊓ (M.slot i 1).trialPairSubspace T.w (W.map γ.toSat.emb) (M.slot j g)) = _ := two.dim₂ T.ends T.deg (X := fun _ => ⊤) (fun _ => lies_top) (cl.mono T.le) k.tame.2
    (liesOn_smul (liesOn_hom _ k.lies) 1 (by
      rintro _ ⟨s, m | ⟨s, m, rfl⟩, rfl⟩; · exact Set.mem_iUnion_of_mem 0 ⟨s, m, rfl⟩
      obtain ⟨n, rfl⟩ := zone_subset m; exact Set.mem_iUnion_of_mem 1 ⟨_, m, congr($frame n)⟩))
  rw [← dim, top_inf_eq, top_inf_eq]
  refine ⟨?_, fun V V' a b e => ?_⟩
  · obtain ⟨m, e⟩ := k.mem
    rw [← γ.toAll.cast_dot, γ.toAll.cast_box, ← f.dim₂ T.ends T.deg c k.wild.2 (liesOn_hom _ k.lies) d box, mul_left_comm,
      show A.goal₂ T.w id h (W.map γ.toAll.emb) = Y' m by rw [e, Arm.goal₂, meet_map]; rfl]
    refine mul_le_mul_of_nonneg_left ((I.lower₂ m n home frame).trans (dim_mono ?_)) (sq_nonneg _)
    rw [e, Arm.goal₂, along_inf, along_inf (X := A.tail ..), along_meet, inf_left_comm, inf_inf_inf_comm, Slot.trialPairSubspace, meet_map, meet_map]
    exact le_of_eq (congrArg₂ _ (iInf_congr fun c => congrArg₂ pre (along_sup.trans (congrArg₂ _ left.symm (right (T.ends.lies_mark _ subset_rfl)).symm)) (by simp [slot, emb_sat]))
      (congrArg₂ _ (congrArg₂ _ (M.main_eq.trans (one_smul ..)).symm left.symm) (congrArg₂ _ M.main_eq.symm (right T.ends.lies_tail).symm)))
  obtain ⟨φ, mφ, lφ⟩ := onto (M := M) a
  obtain ⟨ψ, mψ, lψ⟩ := onto (M := M) b
  obtain ⟨p, ep⟩ := a.mem
  obtain ⟨q, eq⟩ := b.mem
  rw [← wild f c a, ← wild f c b, ← ep, ← eq]
  refine (mul_le_mul_of_nonneg_left ((dim_mono ?_).trans (I.upper₂ p q φ ψ n home frame (ep ▸ mφ) (eq ▸ mψ))) (sq_nonneg _)).trans_eq (by ring)
  have good := ((M.compatible_one i 1).isTrial T.ends T.low a.tame.1 (liesOn_hom _ a.lies)).isTest.step (u := M.slot j g) (fun _ => M.good ..)
    (by convert two.comp (f := fun o : Option Unit => o.elim 1 0) (by decide) with o; cases o <;> rfl) (M.good ..)
  rw [iInf_const] at good
  have le q := img_mono (f := g • M.α j (ψ q)) (lφ i 1 ⊤ (M.good ..))
  simp only [img_iSup, img_top, img_span, one_smul] at le
  refine le_trans ?_ ((lψ j g _ good).trans (iSup_mono le))
  have p k := (M.slot (![i, j] k) (![1, g] k)).port T.ends K.centre_mem
  have drop k l (n : k ≠ l) {y} (m : y ∈ (M.slot (![i, j] l) (![1, g] l)).success T.w) {o : F} (lo : Lies (zone A.frame {4}) o) {μ} :=
    (p l).zero (((p k).lies.2 μ).mono ((two.disjoint n).mono (Set.image_mono zone_subset) (Set.image_mono zone_subset)).subset_compl_right) (keeps_apart ((p l).lies.1.apart
      (γ.sat.emb.lies_iff.2 ((γ.toSat.emb.lies_iff.2 lo).image (![1, g] k))) ((two.disjoint n.symm).mono (Set.image_mono zone_subset) (Set.image_mono zone_subset))) y (Slot.tail_le _ T.ends m.2).2)
  intro y m
  simp only [Slot.solutionMeet, Slot.trialPairSubspace, meet_map, e] at m ⊢
  refine ⟨⟨trivial, mem_meet.2 fun c k => ?_, m.2.1⟩, mem_meet.2 fun c k => ?_, m.2.2⟩
  · have := mem_meet.1 m.1 (c.1.inl S, c.2) (.inl ⟨c, k, rfl⟩)
    exact (drop 0 1 zero_ne_one m.2.2 (a.lies c k ()) (μ := c.1)).1 this
  have := mem_meet.1 m.1 (c.1.inr S, (h • c.2 ·)) (.inr ⟨_, ⟨c, k, rfl⟩, rfl⟩)
  rw [mark₂, sup_comm, show (M.slot i 1).g • γ.toSat.emb (h • c.2 ()) = g • γ.toSat.emb (c.2 ()) by simp [slot, ← same (b.lies c k ())]] at this
  exact (drop 1 0 one_ne_zero m.2.1 (b.lies c k ()) (μ := c.1)).1 this

theorem imitation (box' : ∀ {m m' x x'}, m ⫫ m' → HasClass γ.sat Z (K.a + K.centre) dual m x → HasClass γ.sat Z (K.a + K.centre) dual m' x' →
      HasClass γ.sat (Z.prod Z) T.a₀ dual₂ (Sum.elim m m') (Λ.box x x')) {V : ν → Problem S F Unit} (single : ∀ k, Single T Y (V k))
    (span : γ.sat.rational Z ≤ .span ℝ (.range fun k => Λ.cast γ γ.sat (twisted γ Z T.b (V k))))
    (pairs : ∀ k l, letI W := beside (V k) ((V l).map (h • ·)); Double T h Y' W ∧ twisted γ (Z.prod Z) T.b W = Λ.box (twisted γ Z T.b (V k)) (twisted γ Z T.b (V l)))
    (double : ∀ k, ∃ W, Double T h Y' W ∧ Λ.cast γ γ.sat (twisted γ _ T.b W) = (T.w.C : ℝ) ^ 2 • T.t k) {e : κ → ℝ} (pos : ∀ k, 0 < e k) (null : ∑ k, e k • T.t k ∈ products Z γ.sat) :
    ∃ P, Imitation P (r • Λ.cast γ γ.sat x) T M := by
  obtain ⟨w, ew⟩ : ∃ w, r • Λ.cast γ γ.sat x = w := ⟨_, rfl⟩
  have key {i j} {g : Sym} (n : i ≠ j) (home : g • M.home = M.home) (frame : g • A.frame = h • A.frame) : T.Sees (M.slot i 1) (M.slot j g) ⊤ (Λ.box w w) := by
    obtain ⟨P, cl, le⟩ := I.two f c d box n home frame
    let ℓ := (Λ.dot (P - Λ.box w w)).toLinearMap
    have val t : ℓ (Λ.cast γ γ.sat t) = Λ.dot P (Λ.cast γ γ.sat t) - r ^ 2 * Λ.dot (Λ.box x x) t := by
      rw [← γ.toSat.cast_dot (Λ.box x x), γ.toSat.cast_box]; simp [ℓ, ← ew, sq, mul_assoc]
    have z : products Z γ.sat ≤ ℓ.ker := by
      refine ((Submodule.map₂_eq_span_image2 (Λ.box (X := Z) (Y := Z)).toLinearMap₁₂ ..).ge.trans (Submodule.map₂_le_map₂ span span)).trans ?_
      rw [Submodule.map₂_span_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
      obtain ⟨a, b⟩ := le _ (pairs k l).1
      replace b := b _ _ (single k) (single l) rfl
      rw [(pairs k l).2] at a b; rw [Λ.box_dot_box] at a
      exact (congrArg ℓ (γ.toSat.cast_box ..)).symm.trans ((val _).trans (by rw [Λ.box_dot_box]; linarith))
    have up k : 0 ≤ ℓ (T.t k) := let ⟨W, m, e⟩ := double k
      nonneg_of_mul_nonneg_right (by rw [← smul_eq_mul, ← map_smul, ← e, val]; exact sub_nonneg.2 (le W m).1) (pow_pos (Nat.cast_pos.2 T.w.pos) 2)
    replace z := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (pos k).le (up k)).1 (by simpa only [LinearMap.mem_ker, map_sum, map_smul] using! z null)
    exact ⟨P, cl, fun y m => sub_eq_zero.1 <| (Λ.dot.map_sub₂ ..).symm.trans <|
      (Submodule.span_le (p := ℓ.ker)).2 (Set.range_subset_iff.2 fun k => (mul_eq_zero_iff_left (pos k).ne').1 (z k (by simp))) (T.span.ge m)⟩
  have ap : A.frame ⫫ h • A.frame := disjoint_frames.2 (Frame.image_range ▸ d.mono le_sup_right (Set.image_mono Set.subset_union_right))
  obtain ⟨P, cl, eq⟩ := key zero_ne_one (M.placement_smul_eq I.apart).1 (M.placement_smul_eq I.apart).2
  have square t (m : t ∈ γ.sat.rational _) : Λ.dot ((2⁻¹ : ℝ) • (P + Λ.transpose P)) t = Λ.dot (Λ.box w w) t := by
    rw [Λ.dot.map_smul₂, Λ.dot.map_add₂, dot_transpose, eq t m, eq _ (Germs.transpose_mem m), ← dot_transpose, Λ.transpose_box, smul_eq_mul]; ring
  refine ⟨_, box', fun i g => ?_, fun {i j a l l'} n x y z => ?_, Submodule.smul_mem _ _ (add_mem cl.mem (Germs.transpose_mem cl.mem)), by simp [add_comm], ew ▸ square⟩
  · obtain ⟨p, cl, e⟩ := I.one (T := T) f c i
    exact ⟨p, by simpa only [M.smul_data, mul_one] using cl.smul g, fun y m => LinearMap.eqOn_span (f := (Λ.dot p).toLinearMap) (g := (Λ.dot _).toLinearMap)
      (Set.forall_mem_range.2 fun k => (e _ (single k)).trans (by simp [γ.toSat.cast_dot])) (span m)⟩
  have three {a b c : Frame} (x : a ⫫ b) (y : a ⫫ c) (z : b ⫫ c) : Pairwise (![a, b, c] · ⫫ ![a, b, c] ·) := by simp [Pairwise, Fin.forall_fin_succ, x, y, z, x.symm, y.symm, z.symm]
  have o (a : Frame) : a ⫫ (1 : F) := Frame.apart_iff.2 (lying F _).one_mem
  obtain ⟨g, -, e⟩ := Frame.exists_perm (three M.apart I.apart ap) (three x y z) (fun _ => o _) fun _ => o _
  obtain ⟨Q, cl, eq⟩ := key (g := g⁻¹ * M.put a l') n (by rw [mul_smul, inv_smul_eq_iff, (M.placement_smul_eq y).1]; exact (e 0).symm) (by rw [mul_smul, inv_smul_eq_iff, (M.placement_smul_eq y).2]; exact (e 2).symm)
  refine ⟨Q, ?_, fun t m => (eq t m).trans (square t m).symm⟩
  rw [M.data_congr (h := g * 1) (by rw [mul_one]; exact (M.placement_smul_eq x).imp (·.trans (e 0).symm) (·.trans (e 1).symm)), ← mul_inv_cancel_left g (M.put a l'), ← M.smul_data, ← M.smul_data (k := g)]
  convert cl.smul g; ext1 (_ | _) <;> rfl
end State.Imitates
end GaussianVarieties.Descent
