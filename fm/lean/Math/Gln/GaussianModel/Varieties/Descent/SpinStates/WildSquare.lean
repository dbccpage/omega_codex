import Gln.GaussianModel.Varieties.Descent.SpinStates.LocalOperators
import Gln.GaussianModel.Varieties.Descent.SpinStates.WildCycle
import Gln.GaussianModel.Varieties.Descent.SpinStates.InfinitelyManySpins
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)
variable {F R V κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [OpField V] {S : Blocks} {γ : Germs F R} {L a₀ : ℕ}
  {K : Heart.Probes R S.width} {P : Rig K γ.n L} {l Z : Set Site} {Y : κ → Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)} (B : Big P l Y)
  {c : Frame} {W : Problem S (UltraPower R γ.filter) Unit} (w : IsWild γ a₀ c W)
local notation "𝕌" => UltraPower R γ.filter

namespace Big
abbrev locals := localRing (B.O ∪ l) fun j => 𝕌 ∙ γ.emb (B.μ j)
abbrev ring := localRing (B.O ∪ l) (P.mid.total γ.filter)

theorem mem_locals {x} (m : x ∈ B.ring) : B.v 2 * x * B.u 2 ∈ B.locals :=
  ⟨(lying 𝕌 _).mul_mem (mul_mem (B.inside.lies 2).2 m.1) (B.inside.lies 2).1, (B.inside.part 2).keeps (B.inside.part 2) (mem_keeping.1 <| m.2 ·)⟩

theorem p_mem : B.v 2 * B.u 2 ∈ B.locals := mul_one (B.v 2) ▸ B.mem_locals (one_mem _)

theorem sub_mem (k) : γ.emb (B.sub k).choose ∈ B.locals := let ⟨_, _, p, _, l, e⟩ := (B.sub k).choose_spec
  e ▸ ⟨(lying 𝕌 _).mul_mem l (B.inside.lies 2).1, by simpa only [mul_one] using p.keeps (f := 1) (B.inside.part 2) fun _ => img_one.trans_le inf_le_left⟩
end Big

structure Uses (X : Setting γ.emb.toOpHom) : Prop where
  sites : X.S = B.O ∪ l
  coefs : X.C = .range c
  marks : X.μ = (B.μ <| nth ·)
  p_eq : X.p = B.p
  wild : X.E = imposed (fun j => 𝕌 ∙ γ.emb (B.μ j)) w.mark w.coef

theorem exists_setting [Nonempty S.ι] {C grid} (good : K.Good S L C a₀ grid) (ne : P.mid.wild W ≠ ⊥) (cl : l.Countable) (d : Disjoint (B.O ∪ l) (.range c)) (cZ : Z.Countable) :
    ∃ X, Uses B w X ∧ X.MiddleSummandSupportedOn B.O ∧ ∀ i, Disjoint Z (X.Γ i '' (X.S ∪ X.S' ∪ X.C)) := by
  have cS := B.countable.union cl
  have dP := d.mono_left B.inside.subset
  obtain ⟨e, de⟩ := exists_frame_off (cS.union (Set.countable_range c))
  obtain ⟨q, h⟩ := exists_qubits F e
  obtain ⟨a, range⟩ := exists_range_eq ((cS.union (Set.countable_range e)).union (Set.countable_range c)) ((Set.infinite_range_of_injective c.injective).mono Set.subset_union_right)
  obtain ⟨b, db⟩ := exists_frame_off cZ
  choose Γ eq using fun i => Frame.exists_smul_eq a (piece i b)
  replace eq i : Γ i '' (B.O ∪ l ∪ .range e ∪ .range c) = zone b {i} := by rw [← range, Frame.image_range, eq, zone_one]
  have s := B.inside.summand
  simp only [← B.p_eq] at s
  have ep k : γ.emb.toOpHom (B.p k) = _ := B.p_eq k
  have rel := w.relation P dP good B.inside d
  beta_reduce at rel
  rw [← ep, ← ep, ← ep] at rel
  refine ⟨⟨_, .range e, .range c, q, (B.μ <| nth ·), { toQubits := h, countable := cS.union (Set.countable_range e), disjoint := de.mono_left Set.subset_union_left
                                                       marks := fun _ => (B.marks _).2, idem := fun _ => (B.marks _).1 }, Set.countable_range c,
    d.union_left (de.mono_left Set.subset_union_right).symm, B.p,
    fun k => ⟨γ.emb.lies_iff.1 (s k).1, γ.emb.injective ((map_mul ..).trans (s k).2), fun j => .of_map (f := γ.emb) γ.emb.injective ((s k).3 j)⟩,
    imposed (fun j => 𝕌 ∙ γ.emb (B.μ j)) w.mark w.coef, inferInstance, ?_,
    fun _ p => by rw [ep, ep]; exact w.near P dP good B.inside d p, ?_, Γ, fun _ _ n => by simp only [eq]; exact zone_disjoint (by simpa using n)⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨Set.subset_union_left, γ.emb.lies_iff.1 (show Lies _ (γ.emb _) from B.p_eq 2 ▸ (lying 𝕌 _).mul_mem B.own.2.1 B.own.1),
      fun j => γ.emb.lies_iff.1 (show Lies _ (γ.emb _) by rw [map_mul, B.p_eq]; exact B.own.2.2 _),
      (Neumann.norm_map γ.emb.toRingHom _).ge.trans_lt ((congrArg _ (B.p_eq 2)).trans_lt ((rank_mul_le_left ..).trans_lt B.small)),
      rel⟩, fun i => db.mono_right ((eq i).subset.trans zone_subset)⟩
  · have := w.countable.to_subtype
    exact lies_iInf fun k => lies_pre (by cases w.mark k; exacts [lies_bot, lies_span (γ.emb.lies_iff.2 ((B.marks _).2.mono Set.subset_union_left))])
      ((w.lies_coef k).mono Set.subset_union_right)
  obtain ⟨x, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  rw [show γ.emb.toOpHom (B.p 2) = _ from B.p_eq 2, w.realDim_img_imposed P B.inside d (B.inside.part 2) (B.inside.lies 2).1 (B.inside.lies 2).2 2 le_rfl]
  exact (norm_pos_iff.2 n).trans_le ((norm_le_realDim (P.mid.wild W).subtype ⟨x, m⟩).trans (dim_mono (w.wild_eq P dP).le))

variable {B w} {X : Setting γ.emb.toOpHom} {𝒱 : Ultrafilter ℕ} {Λ : (ℕ → UltraPower R γ.filter) →+* V} {𝒯 : Set (Finset ℕ × F)} (T : X.Spins B.O Z 𝒱 Λ 𝒯) {i j : ℕ}
  {x y x' y' : UltraPower R γ.filter}

def Setting.Spins.spin (i : ℕ) : 𝕌 →+ V := .mk' (fun x => T.c (X.Γ i • (B.v 2 * x * B.u 2))) (by simp [mul_add, add_mul])

variable (X i j x y) in
def Setting.pair := X.Γ i • x * X.Γ j • y

variable (B X i j) in
def subTest (k k' : κ) : Finset ℕ × F := ({i, j}, X.Γ i • (B.sub k).choose * X.Γ j • (B.sub k').choose)

variable (B X i j) in
def quotTest (k k' : κ) (e : F) : Finset ℕ × F :=
  ({i, j}, X.Γ i • (B.quot k).choose * X.Γ j • B.p 2 + X.Γ i • B.p 2 * X.Γ j • (B.quot k').choose + e * (X.Γ i • B.p 2 * X.Γ j • B.p 2))

theorem subTest_eq (k k') : γ.emb.toOpHom (subTest B X i j k k').2 = X.pair i j (γ.emb (B.sub k).choose) (γ.emb (B.sub k').choose) := by simp [subTest]; rfl

theorem quotTest_eq (k k' e) : letI p := B.v 2 * B.u 2; γ.emb.toOpHom (quotTest B X i j k k' e).2 =
    X.pair i j (γ.emb (B.quot k).choose) p + X.pair i j p (γ.emb (B.quot k').choose) + γ.emb e * X.pair i j p p := by simp [quotTest, ← B.p_eq]; rfl

namespace Uses
variable (h : Uses B w X)
include h

theorem mem {t} (a : i ∈ t) (m : x ∈ B.locals) : X.Γ i • x ∈ X.locals t := X.copy_mem a (h.sites ▸ m.1) fun _ => h.marks ▸ m.2 _
theorem p_two : γ.emb.toOpHom (X.p 2) = B.v 2 * B.u 2 := h.p_eq ▸ B.p_eq 2
theorem subset : B.O ∪ l ⊆ X.S ∪ X.S' ∪ X.C := h.sites.superset.trans X.subset
theorem disjoint : Disjoint (B.O ∪ l) (.range c) := h.sites ▸ h.coefs ▸ X.disjoint.mono_left Set.subset_union_left

theorem mem_ring (m : x ∈ B.ring) : X.Γ i • (B.v 2 * x * B.u 2) ∈ T.ring := T.mem (h.mem (Finset.mem_singleton_self i) (B.mem_locals m)) <| by
  rw [X.P_one, map_smul, h.p_two, ← smul_mul', ← mul_assoc, (B.inside.part 2).inv (m.2 none _ (B.inside.part 2).top)]

theorem hom (i) : HomOn B.ring (T.spin i) := ⟨.trans (congrArg T.c (by rw [X.P_one, map_smul, h.p_two, mul_one])) (T.unit {i}), fun a b => .trans (congrArg T.c (by
  rw [← smul_mul']; simp only [← mul_assoc, (B.inside.part 2).inv (a.2 none _ (B.inside.part 2).top)])) (T.hom.2 (h.mem_ring T a) (h.mem_ring T b))⟩

theorem pair_mem (a : x ∈ B.locals) (b : y ∈ B.locals) : X.pair i j x y ∈ X.locals {i, j} := mul_mem (h.mem (by simp) a) (h.mem (by simp) b)

theorem realDim_img_eq_wild : rdim 𝕌 (img X.E (B.v 2 * B.u 2)) = rdim 𝕌 (P.mid.wild W) := by
  rw [h.wild, w.realDim_img_imposed P B.inside h.disjoint (B.inside.part 2) (B.inside.lies 2).1 (B.inside.lies 2).2 2 le_rfl, w.wild_eq P (h.disjoint.mono_left B.inside.subset)]; rfl

variable (n : i ≠ j)
include n

theorem commute (a : Lies (B.O ∪ l) x) (b : Lies (B.O ∪ l) y) : Commute (X.Γ i • x) (X.Γ j • y) := commute_lies ((a.mono h.subset).image _) ((b.mono h.subset).image _) (X.apart n)

theorem pair_mul (b : Lies (B.O ∪ l) y) (a : Lies (B.O ∪ l) x') : X.pair i j x y * X.pair i j x' y' = X.pair i j (x * x') (y * y') :=
  ((h.commute n a b).symm.mul_mul_mul_comm ..).trans (by simp [Setting.pair])

theorem P_eq : γ.emb.toOpHom (X.P {i, j}) = X.pair i j (B.v 2 * B.u 2) (B.v 2 * B.u 2) := by rw [X.P_insert (by simpa), X.P_one, map_mul, map_smul, map_smul, h.p_two]; rfl

theorem rdim_img_pair_eq_mul (a : Lies (B.O ∪ l) x) (b : Lies (B.O ∪ l) y) : rdim 𝕌 (img (X.power X.E {i, j}) (X.pair i j x y)) = rdim 𝕌 (img X.E x) * rdim 𝕌 (img X.E y) := by
  rw [X.power_insert, X.power_one, Setting.pair, rdim_img_inf_mul_of_disjoint (X.apart n) (X.lies_all.image _) (X.lies_all.image _)
    ((a.mono h.subset).image _) ((b.mono h.subset).image _), ← copy_img, ← copy_img, rdim_smul_eq, rdim_smul_eq]

theorem upper (lY : ∀ k, Lies (B.O ∪ l) (Y k)) [∀ k, Module.Finite 𝕌 (Y k)] {k k'} (m : subTest B X i j k k' ∈ 𝒯) : ∃ a : ℕ → F, letI z := Λ (γ.emb <| a ·)
    ‖z‖ ≤ rdim 𝕌 ↥(P.mid.wild W ⊓ Y k) * rdim 𝕌 ↥(P.mid.wild W ⊓ Y k') / rdim 𝕌 (P.mid.wild W) ^ 2 ∧
      (∀ x ∈ B.ring, ∀ y ∈ B.ring, x ∈ Y k → y ∈ Y k' → T.spin i x * T.spin j y ∈ V ∙ z) ∧ ∀ g ∈ B.ring, (∀ x ∈ Y k, x * g = 0) → z * T.spin i g = 0 := by
  have p := B.inside.part 2
  have one k : letI ι := γ.emb (B.sub k).choose; ι * (B.v 2 * B.u 2) = ι ∧ ι * B.v 2 ∈ Y k ∧ rdim 𝕌 (img X.E ι) = rdim 𝕌 ↥(P.mid.wild W ⊓ Y k) ∧
      ∀ x ∈ B.ring, x ∈ Y k → ∃ y ∈ B.locals, y * ι = B.v 2 * x * B.u 2 := by
    obtain ⟨a, b, q, la, lb, e⟩ := (B.sub k).choose_spec
    simp only [e, ← mul_assoc, p.inv q.top.1, true_and]
    refine ⟨q.top.2, ?_, fun x r m => ⟨B.v 2 * x * a, ⟨(lying 𝕌 _).mul_mem (mul_mem (B.inside.lies 2).2 r.1) la,
      p.keeps q fun j => img_le.2 fun y l => ⟨r.2 j y l, Ideal.mul_mem_left _ y m⟩⟩, by rw [q.inv ⟨r.2 none _ p.top, Ideal.mul_mem_left _ _ m⟩]⟩⟩
    rw [e, h.wild, w.realDim_img_imposed P B.inside h.disjoint q la lb 2 inf_le_left, imposed_inf fun c => keeps_apart ((lY k).apart (w.lies_coef c) h.disjoint),
      w.wild_eq P (h.disjoint.mono_left B.inside.subset)]
  have := T.upper (t := {i, j}) (f := (subTest B X i j k k').2) m
  rw [subTest_eq, h.P_eq n, h.pair_mul n (B.sub_mem _).1 B.p_mem.1, (one k).1, (one k').1, Setting.wild, h.rdim_img_pair_eq_mul n (B.sub_mem _).1 (B.sub_mem _).1, (one k).2.2.1,
    (one k').2.2.1, h.p_two, h.realDim_img_eq_wild, Finset.card_pair n] at this
  refine (this rfl).imp fun z ⟨le, fix, kill⟩ => ⟨le, fun x a y b mx my => Ideal.mem_span_singleton'.2 ⟨T.spin i x * T.spin j y, ?_⟩, fun g m z => kill _ (h.mem_ring T m) ?_⟩
  · obtain ⟨x', mx, ex⟩ := (one k).2.2.2 x a mx
    obtain ⟨y', my, ey⟩ := (one k').2.2.2 y b my
    have := fix _ (h.pair_mem mx my)
    rwa [h.pair_mul n my.1 (B.sub_mem _).1, ex, ey, Setting.pair, T.hom.2 (h.mem_ring T a) (h.mem_ring T b)] at this
  · rw [Setting.pair, ← (h.commute n (B.mem_locals m).1 (B.sub_mem _).1).right_comm, ← smul_mul']
    simp only [← mul_assoc, z _ (one k).2.1, zero_mul, smul_zero]

variable (d : Disjoint B.O l) {e : F} (le : Lies (X.Γ i '' l ∪ X.Γ j '' l) e)
include d le

theorem commute_pair (a : Lies B.O x) (b : Lies B.O y) : Commute (γ.emb e) (X.pair i j x y) :=
  have f {i j} (n : i ≠ j) : Disjoint (X.Γ i '' l ∪ X.Γ j '' l) (X.Γ i '' B.O) := .union_left (Set.disjoint_image_of_injective (Equiv.injective _) d.symm)
    ((X.apart n.symm).mono (Set.image_mono (Set.subset_union_right.trans h.subset)) (Set.image_mono (Set.subset_union_left.trans h.subset)))
  (commute_lies (γ.emb.lies_iff.2 le) (a.image _) (f n)).mul_right (commute_lies (γ.emb.lies_iff.2 le) (b.image _) (Set.union_comm .. ▸ f n.symm))

theorem quotTest_mem (k k') : γ.emb.toOpHom (quotTest B X i j k k' e).2 ∈ X.locals {i, j} := by
  have lp := (lying 𝕌 _).mul_mem B.own.2.1 B.own.1
  have pp := h.pair_mem (i := i) (j := j) B.p_mem B.p_mem
  have f {x y} (a : Lies (B.O ∪ l) x ∧ Commute (B.v 2 * B.u 2) x ∧ Lies B.O (B.v 2 * B.u 2 * x)) (b : Lies (B.O ∪ l) y ∧ Commute (B.v 2 * B.u 2) y ∧ Lies B.O (B.v 2 * B.u 2 * y)) :
      Commute (γ.emb e * X.pair i j (B.v 2 * B.u 2) (B.v 2 * B.u 2)) (X.pair i j x y) := by
    rw [commute_iff_eq, mul_assoc, h.pair_mul n B.p_mem.1 a.1, (h.commute_pair n d le a.2.2 b.2.2).eq, (h.commute_pair n d le lp lp).eq, ← mul_assoc, h.pair_mul n b.1 B.p_mem.1,
      a.2.1.eq, b.2.1.eq]
  have mark r := And.intro (γ.emb.lies_iff.2 (B.marks r).2) (And.intro (B.inside.commute 2 r) (B.own.2.2 r))
  have one : Lies (B.O ∪ l) (1 : 𝕌) ∧ Commute (B.v 2 * B.u 2) 1 ∧ Lies B.O (B.v 2 * B.u 2 * 1) := ⟨(lying 𝕌 _).one_mem, .one_right _, by rwa [mul_one]⟩
  rw [quotTest_eq]
  refine add_mem (add_mem (h.pair_mem (B.quot k).choose_spec.1 B.p_mem) (h.pair_mem B.p_mem (B.quot k').choose_spec.1))
    (X.mem_locals ((lying 𝕌 _).mul_mem (γ.emb.lies_iff.2 (le.mono (by simp only [Setting.sites, Finset.set_biUnion_insert, Finset.set_biUnion_singleton, h.sites]; gcongr <;> simp))) pp.1)
      fun a m r => keeps_span ?_)
  obtain rfl | rfl : a = i ∨ a = j := by simpa using m
  exacts [by simpa [Setting.pair, h.marks] using! f (mark (nth r)) one, by simpa [Setting.pair, h.marks] using! f one (mark (nth r))]

set_option maxHeartbeats 600000 in
theorem lower {k k'} (m : quotTest B X i j k k' e ∈ 𝒯) : ∃ z,
    rdim 𝕌 ↥(X.Γ i • (P.mid.wild W ⊓ Y k) ⊓ X.Γ j • (P.mid.wild W ⊓ Y k') ⊓ pre ⊥ (γ.emb e)) / rdim 𝕌 (P.mid.wild W) ^ 2 ≤ ‖z‖ ∧ z * Λ (fun _ => γ.emb e) = 0 ∧
      ∀ g ∈ B.ring, ((∀ x ∈ Y k, x * g = 0) → z * T.spin i g = 0) ∧ ((∀ x ∈ Y k', x * g = 0) → z * T.spin j g = 0) := by
  have p := B.inside.part 2
  have lp := B.p_mem.1
  have lu := (B.inside.lies 2).1
  have o := (lying 𝕌 _).mul_mem B.own.2.1 B.own.1
  have := T.lower (t := {i, j}) (f := (quotTest B X i j k k' e).2) m
  have eq := quotTest_eq (B := B) (X := X) (i := i) (j := j) k k' e
  generalize γ.emb.toOpHom (quotTest B X i j k k' e).2 = t at this eq
  obtain ⟨⟨l₁, -⟩, a₁, b₁, c₁, d₁⟩ := (B.quot k).choose_spec
  obtain ⟨⟨l₂, -⟩, a₂, b₂, c₂, d₂⟩ := (B.quot k').choose_spec
  generalize γ.emb (B.quot k).choose = π₁, γ.emb (B.quot k').choose = π₂ at *
  have fix : X.pair i j (B.v 2 * B.u 2) (B.v 2 * B.u 2) * t = t := by
    rw [eq, mul_add, mul_add, ← (h.commute_pair n d le o o).left_comm, h.pair_mul n lp l₁, h.pair_mul n lp lp, h.pair_mul n lp lp, a₁, a₂, p.idem]
  rw [h.P_eq n] at this
  obtain ⟨z, big, kill⟩ := this fix
  replace kill {x y} (a : x ∈ B.locals) (b : y ∈ B.locals) (ex : x * (B.v 2 * B.u 2) = x) (ey : y * (B.v 2 * B.u 2) = y) :
      z * T.c (X.pair i j (π₁ * x) (B.v 2 * B.u 2 * y) + X.pair i j (B.v 2 * B.u 2 * x) (π₂ * y) + γ.emb e * X.pair i j (B.v 2 * B.u 2 * x) (B.v 2 * B.u 2 * y)) = 0 := by
    have := kill _ (h.pair_mem a b) (by rw [h.pair_mul n b.1 lp, ex, ey])
    rwa [eq, add_mul, add_mul, mul_assoc (γ.emb e), h.pair_mul n lp a.1, h.pair_mul n lp a.1, h.pair_mul n l₂ a.1] at this
  have spin {x y} (a : x ∈ B.ring) (b : y ∈ B.ring) : T.c (X.pair i j (B.v 2 * x * B.u 2) (B.v 2 * y * B.u 2)) = T.spin i x * T.spin j y := T.hom.2 (h.mem_ring T a) (h.mem_ring T b)
  have zero x : X.pair i j 0 x = 0 ∧ X.pair i j x 0 = 0 := by simp [Setting.pair]
  refine ⟨z, le_trans ?_ big, ?_, fun g m => ⟨fun k => ?_, fun k => ?_⟩⟩
  · have pos := X.pos
    rw [h.p_two, h.realDim_img_eq_wild] at pos
    rw [Setting.wild, ← fix, ← img_img, ← relDim_bot (A := img (img ..) t), relDim_img_eq_relDim_pre, relDim_eq_sub_inf, h.rdim_img_pair_eq_mul n lp lp, h.p_two, h.realDim_img_eq_wild, Finset.card_pair n, ← sq, sub_div,
      div_self (by positivity), sub_sub_cancel]
    refine div_le_div_of_nonneg_right (le_trans (dim_mono fun x m => ?_) (Marked.realDim_map_le₂ (g := .mulRight 𝕌 (X.pair i j (B.v 2) (B.v 2))))) (by positivity)
    have one {i j k π} (n : i ≠ j) (m : x ∈ X.Γ i • (P.mid.wild W ⊓ Y k)) (c : ∀ x ∈ P.mid.total γ.filter none ⊓ Y k, x * B.u 2 * π = 0) :
        x * X.Γ i • (B.u 2 * B.v 2) = x ∧ x * X.Γ i • (B.u 2 * π) = 0 ∧ x * X.pair i j (B.u 2) (B.u 2) ∈ X.Γ i • X.E := by
      obtain ⟨x, rfl⟩ := MulAction.surjective (X.Γ i) x
      rw [mem_copy, inv_smul_smul, w.wild_eq P (h.disjoint.mono_left B.inside.subset)] at m
      simp only [Setting.pair, ← smul_mul', ← mul_assoc, p.inv m.1.1, c x ⟨m.1.1, m.2⟩, smul_zero, true_and]
      refine keeps_apart ((X.lies_all.image _).apart ((lu.mono h.subset).image _) (X.apart n)) _ ?_
      rw [mem_copy, inv_smul_smul, h.wild]
      exact img_imposed p.into (fun _ => commute_lies (w.lies_coef _) lu h.disjoint.symm) (mul_mem_img m.1.2)
    obtain ⟨f₁, z₁, m₁⟩ := one n m.1.1 c₁
    obtain ⟨f₂, z₂, m₂⟩ := one n.symm m.1.2 c₂
    have back : x * X.pair i j (B.u 2) (B.u 2) * X.pair i j (B.v 2) (B.v 2) = x := by rw [mul_assoc, h.pair_mul n lu (B.inside.lies 2).2, Setting.pair, ← mul_assoc, f₁, f₂]
    refine ⟨x * X.pair i j (B.u 2) (B.u 2), ⟨mem_img.2 ⟨x * X.pair i j (B.u 2) (B.u 2), ?_, by rw [← h.pair_mul n (B.inside.lies 2).2 lu, ← mul_assoc, back]⟩, mem_pre.2 ?_⟩, back⟩
    · rw [X.power_insert, X.power_one]
      exact ⟨m₁, by rwa [Setting.pair, (h.commute n lu lu).eq]⟩
    rw [mul_assoc, eq, mul_add (X.pair ..), mul_add (X.pair ..), ← (h.commute_pair n d le B.own.1 B.own.1).left_comm, h.pair_mul n lu l₁, h.pair_mul n lu lp (y' := π₂), mul_add, mul_add, Setting.pair,
      Setting.pair, (h.commute n ((lying 𝕌 _).mul_mem lu lp) ((lying 𝕌 _).mul_mem lu l₂)).eq]
    simp only [← mul_assoc x, z₁, z₂, show x * γ.emb e = 0 from m.2, zero_mul, add_zero, zero_mem]
  · have := kill B.p_mem B.p_mem p.idem p.idem
    simp only [p.idem, ← mul_assoc π₁, ← mul_assoc π₂, b₁, b₂, zero_mul, zero, zero_add] at this
    have f i : X.Γ i '' l ⊆ Z ∪ ⋃ i, X.Γ i '' (X.S \ B.O) :=
      Set.subset_union_of_subset_right (Set.subset_iUnion_of_subset i (Set.image_mono (Set.subset_sdiff.2 ⟨h.sites ▸ Set.subset_union_right, d.symm⟩))) _
    rwa [T.spect (x := γ.emb e) _ (T.home.lies.apart (γ.emb.lies_iff.2 (le.mono (Set.union_subset (f i) (f j)))) T.off), ← h.P_eq n, T.unit, mul_one] at this
  · obtain ⟨y, a, b, c, e⟩ := d₁ g m k
    have s := spin m (one_mem _)
    rw [mul_one, (h.hom T j).1, mul_one] at s
    simpa only [p.idem, mul_assoc _ _ y, c, e, mul_zero, zero, add_zero, s] using kill a B.p_mem b p.idem
  · obtain ⟨y, a, b, c, e⟩ := d₂ g m k
    have s := spin (one_mem _) m
    rw [mul_one, (h.hom T i).1, one_mul] at s
    simpa only [p.idem, mul_assoc _ _ y, c, e, mul_zero, zero, add_zero, zero_add, s] using kill B.p_mem a p.idem b
end Uses
end GaussianVarieties.Descent
