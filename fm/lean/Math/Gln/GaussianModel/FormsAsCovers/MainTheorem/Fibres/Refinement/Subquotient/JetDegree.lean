import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.SectionJets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.JetGraph
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ModelScalars

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Prime.Yoneda
open Model.Over (wideSec_mono mem_wideSec Flat)
open Grand.Limit (Divisors IsConvex)
open Products.Lat (unit unit_mem)

variable {F P P₀ : Type} [OpField F] [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {Y : X.Over} {Y₀ : X₀.Over} {H : (convex P).Convex}
  {M : Y.Mod H} {D : P → ℝ}

scoped instance flatAlgebra : Algebra ℚ Y.flat.Fn := (Y.steady.comp (algebraMap ℚ _)).toAlgebra' fun q s => NearSectionPair.commute_steady ⟨_, Set.algebraMap_mem_center q⟩ s

theorem mem_wideSec_of_near {y} (c : IsConvex D) (h : ∀ δ > 0, ∃ D', IsConvex D' ∧ (∀ p, D' p ≤ D p + δ * X.weak p) ∧ y ∈ Y.wideSec D') : y ∈ Y.wideSec D := by
  obtain ⟨a, rfl⟩ := mk₃_surjective y
  refine (mem_wideSec c).2 ⟨a, rfl, fun V v => ?_⟩
  obtain ⟨δ, pos, k⟩ := Model.Over.exists_mem_nearby c v
  obtain ⟨D', c, l, m⟩ := h δ pos
  obtain ⟨b, e, t⟩ := (mem_wideSec c).1 m
  exact Model.Over.nearby_congr t (mk₃_eq_iff.1 e) (k D' c l)

theorem countable_nearby (Y : X.Over) (D) : (Y.nearby D).IsCountablyGenerated :=
  ((Y.hasBasis_nearby D).to_hasBasis (p' := fun _ : ℕ => True) (s' := fun n => {a | Y.IsNearly (1 / (n + 1)) D a})
    (fun _ p => (exists_nat_one_div_lt p).imp fun _ l => ⟨trivial, fun _ => .mono l.le le_rfl⟩) fun _ _ => ⟨_, Nat.one_div_pos_of_nat, le_rfl⟩).isCountablyGenerated

section
variable (left : Y₀.Ring →+* Y₀.flat.Fn) (Z : Subring Y₀.flat.Fn) (deg : ℝ × ℝ →ₗ[ℝ] P₀ → ℝ) {D D' : P₀ → ℝ}

def IsLoose (D : P₀ → ℝ) (s : Y₀.Ring) : Prop :=
  ∃ (x : Subring.center Y₀.Ring) (u v : ℝ × ℝ), IsUnit x.1 ∧ x.1 ∈ Y₀.all.sec (deg u) ∧ x * s ∈ Y₀.all.sec (D + deg v)

def nearSec (D : P₀ → ℝ) : AddSubgroup Y₀.flat.Fn := Y₀.wideSec D ⊓ .closure (Set.image2 (left · * ·) {s | IsLoose deg D s} (fractions Z))

variable {left Z deg}

theorem IsLoose.of {s} (v) (m : s ∈ Y₀.all.sec (D + deg v)) : IsLoose deg D s := ⟨1, 0, v, isUnit_one, Y₀.all.one (map_zero _).ge, by simpa⟩

theorem mul_mem_nearSec (comm : ∀ s, ∀ z ∈ Z, Commute (left s) z) {s t} (p : s ∈ nearSec left Z deg D) (q : t ∈ nearSec left Z deg D') : s * t ∈ nearSec left Z deg (D + D') := by
  let G := AddSubgroup.closure (Set.image2 (left · * ·) {s | IsLoose deg (D + D') s} (fractions Z))
  refine ⟨Y₀.wide.mul p.1 q.1, (AddSubgroup.closure_le (G.comap (.mulRight t))).2 ?_ p.2⟩
  rintro _ ⟨a, ⟨x, u, v, i, m, k⟩, z, o, rfl⟩
  refine (AddSubgroup.closure_le (G.comap (.mulLeft (left a * z)))).2 ?_ q.2
  rintro _ ⟨b, ⟨x', u', v', i', m', k'⟩, z', o', rfl⟩
  refine AddSubgroup.subset_closure ⟨a * b, ⟨x * x', u + u', v + v', i.mul i', deg.map_add .. ▸ Y₀.all.mul m m', ?_⟩, _, (fractions Z).mul_mem o o',
    (congrArg (· * _) (map_mul ..)).trans (o.elim fun _ h => (commute_of_den h.1 h.2 (comm b)).mul_mul_mul_comm ..)⟩
  rw [Subring.coe_mul, Commute.mul_mul_mul_comm (Subring.mem_center_iff.1 x'.2 a).symm, map_add, add_add_add_comm]; exact Y₀.all.mul k k'

end

variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} (T : NearSectionPair H S) (ι : F →ₒ Y₀.Fn) {L : Flat fun _ => M} {w : (P₀ → ℝ) × (P → ℝ)} {u : ℝ × ℝ}

structure IsShared (w : (P₀ → ℝ) × (P → ℝ)) : Prop where
  fst : ∃ n φ, (X₀.val n · φ) = w.1
  snd : ∃ n φ, (X.val n · φ) = w.2
  out : ∃ x : ℕ → F, (∀ l, IsUnit (x l) ∧ x l ∈ S.fixedElements T.reserved) ∧ Tendsto (ι <| x ·) late (Y₀.nearby w.1) ∧ Tendsto (T.ι <| x ·) late (Y.nearby w.2)

variable {T} (σ : Second M) (R : T.Trivial L)

abbrev pairs : Subring (Y.Ring × Y₀.flat.Fn) := (σ.graph R).map (.prodMap (.id _) (Prime.Yoneda.up ι).toRingHom)

abbrev jetRing : Subring Y₀.flat.Fn := (pairs ι σ R).map (.snd ..)

variable {ι σ R} (even : T.IsEven L) (big : 0 < X.vol (T.deg 1))
include even big

theorem IsShared.exists_unit (h : IsShared T ι w) (poly : ∀ {z}, S.IsPoly 0 z → Prime.Yoneda.up ι z ∈ Y₀.wideSec 0) (pos : 0 ≤ u) (le : w.2 ≤ (T.deg u).1) :
    ∃ (x : Y.Ringˣ) (y : Y₀.flat.Fnˣ), (x.1, y.1) ∈ dens (pairs ι σ R) ∧ (x.1 ∈ Y.all.sec w.2 ∧ y⁻¹.1 ∈ Y₀.wideSec (-w.1)) ∧
      x⁻¹.1 ∈ Y.all.sec (-w.2) ∧ y.1 ∈ Y₀.wideSec w.1 := by
  obtain ⟨a, b⟩ := w
  obtain ⟨⟨m, ψ, rfl : _ = a⟩, ⟨n, φ, rfl : _ = b⟩, x, good, s, t⟩ := h
  have c₀ := Divisors.unit_mem (X₀.unit m ψ); have c := Divisors.unit_mem (X.unit n φ)
  have := countable_nearby Y₀ (X₀.val m · ψ); have := countable_nearby Y (X.val n · φ)
  obtain ⟨j, lim, -⟩ := exists_seq_forall_of_frequently ((Frequently.of_forall (f := late.1) fun _ => trivial).filter_mono (le_inf s.le_comap t.le_comap))
  simp only [tendsto_inf, tendsto_comap_iff] at lim
  obtain ⟨ℓ, mirrored, top⟩ := ((R.eventually_slow even big c (fun l => (good (j l)).2) lim.2 T.off_free).and
    (eventually_countable_forall.2 fun n => Prime.Yoneda.eventually_slow ((eventually_ge_atTop n).mono fun _ l => .of_forall fun _ => l))).exists
  have mono : T.IsMonomial φ (mk₃ fun q => x (j (ℓ q))) :=
    ⟨(Pi.isUnit_iff.2 fun _ => (good _).1).map mk₃, mirrored, (mem_wideSec c).2 ⟨_, (up_mk ..).symm, lim.2.comp (tendsto_atTop.2 top)⟩⟩
  obtain ⟨⟨z, jets⟩, g, move⟩ := And.intro (σ.exists_jets R pos (unit_mem Y le)) (exists_move_eq T.free (mk₃ fun q => x (j (ℓ q))))
  obtain ⟨ν, inv, narrow, eq⟩ := mono.exists_factor even big le ((Second.hasJets_central _ jets.1).1 jets)
  obtain ⟨y, same⟩ := (((mono.isUnit.map (moveHom T.free)).mul inv).map (Prime.Yoneda.up ι))
  replace same : y.1 = Prime.Yoneda.up ι z := same.trans (congrArg _ eq)
  have mem : y.1 ∈ Y₀.wideSec (X₀.val m · ψ) := by
    rw [same, ← eq, map_mul, move, map_smul]
    exact wideSec_mono (add_zero _).le (Y₀.wide.mul (smul_mem_wideSec c₀ g ((mem_wideSec c₀).2 ⟨_, (up_mk ..).symm, lim.1.comp (tendsto_atTop.2 top)⟩)) (poly narrow))
  have one {φ χ : X.E n} (e : φ + χ = 0) : (unit Y φ).1 * unit Y χ = 1 := by rw [← Subring.coe_mul, ← Products.Lat.unit_add, e]; simp
  refine ⟨⟨_, _, one (add_neg_cancel φ), one (neg_add_cancel φ)⟩, y, ⟨⟨⟨(_, z), ⟨u, jets⟩, Prod.ext rfl same.symm⟩, Prod.isUnit_iff.2 ⟨⟨⟨_, _, one (add_neg_cancel φ), one (neg_add_cancel φ)⟩, rfl⟩, y.isUnit⟩⟩, ?_⟩,
    ⟨unit_mem Y fun _ => le_rfl, wideSec_mono (fun _ => (map_neg ..).le) (inv_mem_wideSec mem)⟩, unit_mem Y fun _ => (map_neg ..).le, mem⟩
  rintro _ ⟨⟨s, z'⟩, ⟨v, k⟩, rfl⟩
  have comm := Subring.mem_center_iff.1 (unit Y φ).2 s
  exact Prod.ext comm (same ▸ Commute.map (show Commute z' z from (k.mul jets).2.unique (by rw [comm, add_comm]; exact (jets.mul k).2)) (Prime.Yoneda.up ι)).eq

variable (σ R) in
theorem exists_matches (lies : ∀ {u s z}, σ.HasJets R u s z → Lies T.reserved z)
    (left : Y₀.Ring →+* Y₀.flat.Fn) (mem : ∀ {D s}, s ∈ Y₀.all.sec D → left s ∈ Y₀.wideSec D) (off : ∀ s, Lies T.reservedᶜ (left s))
    (deg zeros : ℝ × ℝ →ₗ[ℝ] (P₀ → ℝ) × (P → ℝ)) (same : ∀ v, (deg v).2 = (T.deg v).1) (poly : ∀ {v z}, 0 ≤ v → S.IsPoly v z → Prime.Yoneda.up ι z ∈ Y₀.wideSec (deg v).1)
    (convex : ∀ v ≥ 0, IsConvex (zeros v).1 ∧ 0 ≤ zeros v) (V : Submodule ℚ ((P₀ → ℝ) × (P → ℝ))) (shared : ∀ w ∈ V, IsShared T ι w)
    (half : ∀ p q : ℚ, deg (p, q) - zeros (p, q) ∈ V) : ∃ J : Jets Y.Ring Y₀.flat.Fn Y₀.all, J.near = nearSec left (jetRing ι σ R) (.fst .. ∘ₗ deg) ∧ J.left = left ∧
      (∀ {u s z}, σ.HasJets R u s z → s ∈ J.ring ∧ J.right s = Prime.Yoneda.up ι z) ∧
      ∀ w ∈ Submodule.span ℚ {w ∈ V | ∃ v, 0 ≤ w + zeros v}, ∀ g ≥ 0, J.Matches Y.all (w + zeros g).1 (w + zeros g).2 := by
  have comm (s) : ∀ p ∈ pairs ι σ R, Commute (left s) p.2 := by
    rintro _ ⟨p, ⟨u, h⟩, rfl⟩; exact (Apart.commute ⟨_, (Prime.Yoneda.up ι).lies_iff.2 (lies h), off s⟩).symm
  have close {D y} (m : y ∈ Y₀.wideSec D) (k : y ∈ fractions (jetRing ι σ R)) (l : IsLoose (Y₀ := Y₀) (.fst .. ∘ₗ deg) D 1) : y ∈ nearSec left (jetRing ι σ R) (.fst .. ∘ₗ deg) D :=
    ⟨m, AddSubgroup.subset_closure ⟨1, l, y, k, by simp⟩⟩
  obtain ⟨J, near, first, mul, val⟩ := exists_jets (F := Y₀.all) (pairs ι σ R)
    (by rintro _ ⟨⟨s, z⟩, ⟨u, h⟩, rfl⟩ (rfl : s = 0); exact (congrArg (Prime.Yoneda.up ι) (h.2.unique (Second.HasJets.zero h.2.1).2)).trans (map_zero _))
    (nearSec left (jetRing ι σ R) (.fst .. ∘ₗ deg)) (mul_mem_nearSec fun s => Set.forall_mem_image.2 (comm s)) left
    (fun {_ s} m => ⟨mem m, AddSubgroup.subset_closure ⟨s, .of 0 (by simpa), 1, one_mem _, mul_one _⟩⟩) comm
  have right {u s z} (h : σ.HasJets R u s z) : s ∈ J.ring ∧ J.right s = Prime.Yoneda.up ι z := val (s, _) (le_fractions _ ⟨(s, z), ⟨u, h⟩, rfl⟩)
  let Good (w : (P₀ → ℝ) × (P → ℝ)) := J.Matches Y.all w.1 w.2
  let G : AddSubgroup ((P₀ → ℝ) × (P → ℝ)) := ⟨⟨⟨{w | ∀ D, Good (w + D) ↔ Good D}, fun a b D => by rw [add_assoc, a, b]⟩, by simp⟩, fun a D => by rw [← a, add_neg_cancel_left]⟩
  have low {w u} (m : w ∈ V) (le : w ≤ deg u) : w ∈ G := fun D => by
    obtain ⟨x, y, den, a, b⟩ := (shared w m).exists_unit (σ := σ) (R := R) even big (by simpa using fun {z} => poly (z := z) le_rfl) (le_sup_right (a := u)) ((le.2.trans_eq (same u)).trans (T.mono le_sup_left))
    have p := val _ (le_fractions _ den.1.1); have q := val (x⁻¹.1, y⁻¹.1) ⟨_, den, Set.mem_of_eq_of_mem (Prod.ext x.mul_inv y.mul_inv) (pairs ι σ R).one_mem⟩
    have d : y.1 ∈ dens (jetRing ι σ R) := ⟨⟨⟨_, den.1.1, rfl⟩, y.isUnit⟩, Set.forall_mem_image.2 fun p m => congrArg Prod.snd (den.2 p m)⟩
    have one := close b.2 (le_fractions _ d.1.1) <| by
      obtain ⟨n, φ, e⟩ := (shared w m).1
      exact ⟨unit Y₀ φ, u, 0, (IsUnit.of_mul_eq_one (unit Y₀ (-φ)) ((Products.Lat.unit_add Y₀ φ _).symm.trans (by simp))).map (Subring.subtype _),
        unit_mem Y₀ (e.trans_le le.1), by simpa using unit_mem Y₀ e.le⟩
    have two := close a.2 ⟨_, d, y.mul_inv ▸ one_mem _⟩ (.of u (Y₀.all.one (le_neg_add_iff_le.2 le.1)))
    refine ⟨fun k => ?_, (Jets.Matches.add · x⁻¹ b.1 ⟨p.1, by rwa [inv_inv, p.2, near]⟩ mul)⟩
    simpa only [Prod.fst_add, Prod.snd_add, neg_add_cancel_left] using k.add (u := -w.1) (u' := -w.2) x (by rw [neg_neg]; exact a.1) ⟨q.1, by rwa [q.2, near]⟩ mul
  have mono : Monotone zeros := fun a b l => by simpa using (convex _ (sub_nonneg.2 l)).2
  have legs {p q : ℚ} (a : 0 ≤ ((p, q) : ℝ × ℝ)) : deg (p, q) - zeros (p, q) ∈ G := low (half p q) (sub_le_self _ (convex _ a).2)
  have polar {w v} (m : w ∈ V) (le : 0 ≤ w + zeros v) : w ∈ G := by
    obtain ⟨⟨p, a⟩, q, b⟩ := And.intro (exists_rat_gt (v ⊔ 0).1) (exists_rat_gt (v ⊔ 0).2)
    obtain ⟨l, z⟩ := sup_le_iff.1 (show v ⊔ 0 ≤ ((p : ℝ), (q : ℝ)) from ⟨a.le, b.le⟩)
    simpa using sub_mem (legs z) (low (u := (p, q)) (sub_mem (half p q) m) (by rw [sub_sub, add_comm]; exact sub_le_self _ (le.trans (add_le_add le_rfl (mono l)))))
  refine ⟨J, near, first, right, fun w m g pos s k => ?_⟩
  have unit : IsConvex w.1 := let ⟨n, φ, e⟩ := (shared w (Submodule.span_le.2 (Set.sep_subset ..) m)).1; e ▸ Divisors.unit_mem (X₀.unit n φ)
  replace m : ∀ q : ℚ, q • w ∈ G := Submodule.span_induction (s := {w ∈ V | ∃ v, 0 ≤ w + zeros v}) (p := fun w _ => ∀ q : ℚ, q • w ∈ G) (fun w ⟨m, v, le⟩ q => by
    wlog z : 0 ≤ q generalizing q
    · simpa using this (-q) (by linarith)
    exact polar (v := (q : ℝ) • v) (V.smul_mem q m) (by rw [map_smul, Rat.cast_smul_eq_qsmul, ← smul_add]; exact smul_nonneg z le))
    (by simp) (fun _ _ _ _ a b q => smul_add q _ (_ : (P₀ → ℝ) × (P → ℝ)) ▸ add_mem (a q) (b q)) (fun r _ _ a q => smul_smul q r (_ : (P₀ → ℝ) × (P → ℝ)) ▸ a _) m
  have above {θ : ℝ} (z : 0 < θ) : ∃ v, (0 ≤ v ∧ deg v - zeros v ∈ V) ∧ v ≤ g + θ • 1 ∧ s ∈ J.ring ∧ J.right s ∈ J.near (w + zeros v).1 := by
    obtain ⟨⟨p, a⟩, q, b⟩ := And.intro (exists_rat_btwn (lt_add_of_pos_right g.1 z)) (exists_rat_btwn (lt_add_of_pos_right g.2 z))
    have l : g ≤ (↑p, ↑q) := ⟨a.1.le, b.1.le⟩
    refine ⟨_, ⟨pos.le.trans l, half p q⟩, ⟨by simpa using a.2.le, by simpa using b.2.le⟩, ((one_smul ℚ w ▸ m 1) _).2 ((legs (pos.le.trans l) _).1 ?_) (Y.sec_le (add_le_add le_rfl (mono l).2) k)⟩
    rw [sub_add_cancel]
    exact fun s m => let ⟨z, h⟩ := σ.exists_jets R (pos.le.trans l) (same _ ▸ m); ⟨(right h).1, by
      rw [(right h).2, near]; exact close (poly h.2.1 h.2.poly) (le_fractions _ ⟨_, ⟨(s, z), ⟨_, h⟩, rfl⟩, rfl⟩) (.of (-(↑p, ↑q)) (Y₀.all.one (by rw [map_neg]; simp)))⟩
  rw [near] at above ⊢
  refine ⟨(above one_pos).choose_spec.2.2.1, mem_wideSec_of_near (Divisors.add_mem unit (convex g pos).1) fun δ z => ?_, ?_⟩; swap
  · obtain ⟨v, ⟨z, mem⟩, -, -, -, k⟩ := above one_pos
    obtain ⟨n, φ, e⟩ := (shared _ mem).1
    refine AddSubgroup.closure_mono (Set.image2_subset_right (s := {s | IsLoose (Y₀ := Y₀) (.fst .. ∘ₗ deg) (w + zeros v).1 s})
      (s' := {s | IsLoose (Y₀ := Y₀) (.fst .. ∘ₗ deg) (w + zeros g).1 s})
      fun s ⟨x, a, b, i, m, k⟩ => ⟨Products.Lat.unit Y₀ φ * x, v + a, v + b,
      ((IsUnit.of_mul_eq_one (Products.Lat.unit Y₀ (-φ)) ((Products.Lat.unit_add Y₀ φ _).symm.trans (by simp))).map (Subring.subtype _)).mul i, ?_, ?_⟩) k
    · rw [map_add]; exact Y₀.all.mul (unit_mem Y₀ (e.trans_le (sub_le_self _ (convex v z).2.1))) m
    rw [Subring.coe_mul, mul_assoc, map_add]
    exact Y₀.sec_le (fun p => by have := (convex g pos).2.1 p; dsimp at *; linarith) (Y₀.all.mul (unit_mem Y₀ e.le) k)
  obtain ⟨C, C0, le⟩ := (convex 1 zero_le_one).1.isDivisor.exists_le
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt z C
  obtain ⟨v, -, l, -, k⟩ := above θ0
  refine ⟨_, Divisors.add_mem unit (convex _ (add_nonneg pos (smul_nonneg θ0.le zero_le_one))).1, fun p => ?_, wideSec_mono (add_le_add le_rfl (mono l).1) k.1⟩
  have := Grand.Limit.majorant_pos p
  rw [map_add, map_smul]; dsimp
  grw [le_of_abs_le (le p), ← X₀.le_weak, ← lt]; linarith

end FormsAsCovers.Summit.Fibres.Finer
