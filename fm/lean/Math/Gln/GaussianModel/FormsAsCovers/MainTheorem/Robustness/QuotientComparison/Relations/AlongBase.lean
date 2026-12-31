import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.BaseTransport
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.DefectsAndLengths

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations QuaternionForms Filter Set
open GaussianFoundations.Laurent hiding reach
open Transport (fixed ground)
open RamanujanBound (GrMod)
open Products.Rough (dm HasLengths)
open Covers (Cvx)
open Robustness.Exact (off)
open Robustness.Link (kos gauge_le)

variable {P : Type} [Grand.Limit.Divisors P] {d n : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {a b c e h w : Deg H} {η θ θ₂ C : ℝ}
  {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {W : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)}

local notation "Scalar" => Subring.center X.self.Ring

structure Moves (g : ∀ j, M ⟶ W j) (η : ℝ) (a b : Deg H) (y : Scalar) : Prop where
  mem : y.1 ∈ X.self.all.sec ↑(b - a)
  cv : Cvx a
  cover : off Rk (hit M a b y) ≤ .ofReal η
  side (j : Bool) : off Rk (hit (W j) a b y) ≤ .ofReal η

structure Source (O : Order X H) (low : Deg H → Deg H) (k₀ o₀ : Deg H) (g : ∀ j, M ⟶ W j) (U : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) (T : Set (Deg H)) (t₀ t : Deg H → Deg H) (β : Deg H → ℝ)
    (y : Deg H → Scalar) (w h : Deg H) (n : ℕ) (C η θ θ₂ : ℝ) : Prop where
  onto (j a : _) : Function.Surjective ((g j).app a).hom
  windows : ∀ a ∈ O.rows, ∀ u ∈ [w, h], ∃ x : Fin (d + 1) → Scalar, (∀ i, (x i).1 ∈ X.self.all.sec u) ∧ ∀ j, ∀ i ≤ n, ∀ l ≤ (1 : ℕ), letI b := t₀ a + i • w + l • h
    kos Rk (W j) (X.self.all.cen u <| x ·) u b ≤ .ofReal η ∧ 4 * C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj b)) ≤ 1
  moves : ∀ a ∈ O.rows, ∃ (c : Deg H) (z z₀ z₁ : Scalar), (z.1 ∈ X.self.all.sec ↑(k₀ - w) ∧ z₀.1 ∈ X.self.all.sec ↑(k₀ + o₀ - c) ∧ z₁.1 ∈ X.self.all.sec ↑(low a - (k₀ + o₀) - (t₀ a - c))) ∧
    Rk ⊤ ((Products.GradedSubmodules.gen (M := M) (a := c) ⊤).1 (t₀ a) ⊔ ((g true).app _).hom.ker ⊓ ((g false).app _).hom.ker) ≤ .ofReal η ∧
    ∀ i ≤ n + d + 1, ∀ l ≤ (2 : ℕ), Moves g η (t₀ a + i • w + l • h) (low a + i • k₀ + l • h) (z ^ i * (z₁ * z₀))
  ties : ∀ a ∈ O.rows, 0 < β a ∧ ∀ o ∈ [0, (d + 1 : ℝ)⁻¹ • h], t a + o ∈ T ∧ IsNearIsoToQuotients ⊤ (U (t a + o)) (fun j => ((g j).app _).hom.ker) (.ofReal η) ∧ Moves g η (t a + o + β a • O.Z) (low a + o) (y a)
  kills (j : Bool) : ∀ a ∈ O.rows, ∀ z ∈ O.𝒵, (W j).act a (a + z) (X.self.all.of z 1) = 0
  units (j : Bool) {f : X.F} : ∀ a ∈ O.rows, ∀ b ∈ O.rows, (b - a, f) ∈ O.units → (a - low a).1 ≤ (b - low b).1 ∧ fixed _ f ∈ X.self.all.sec ↑(low b - low a) ∧
    off Rk (hit (W j) (low a) (low b) (fixed _ f)) ≤ .ofReal η
  letters {f : X.F} : ∀ a ∈ O.rows, ∀ b ∈ O.rows, (b - a, f) ∈ O.letters → ∃ c ∈ T, ∃ (σ q : _) (z : Scalar), (β b = β a ∧ y b = z * y a ∧ z.1 ∈ X.self.all.sec ↑(low b - t b - (low a - t a))) ∧
    IsSharpRatio O.p θ θ₂ (b - a) (a - (c + (low a - t a))) (ground X.self f) σ (q * z) ∧ 
    (Injects M O.p θ (η / 2) (c + (low a - t a)) ∧ Cvx (t a - c) ∧ Cvx (c + β a • O.Z) ∧ Cvx (c + (low a - t a)) ∧ dm (U (t a)) ≤ dm (U c) + η ∧ off Rk (hit M (c + β a • O.Z) (c + (low a - t a)) (y a)) ≤ .ofReal η) ∧
    ∀ r ∈ [(a, σ), (b, q)], letI o := (d + 1 : ℝ)⁻¹ • h; letI v := o - (r.1 - low r.1); (Cvx o ∧ Cvx (t r.1 + o - c)) ∧ ∃ x : Fin (d + 1) → Scalar, Products.Lat.Divides X.self x v (d • v.1) ∧ ∀ i,
      (x i * r.2 ∈ X.self.all.sec ↑(t r.1 + o - c) ∧ Rk ((U c).map (hit M c (t r.1 + o) (x i * r.2))) (U _) ≤ .ofReal η) ∧
        (x i).1 ∈ X.self.all.sec o ∧ Rk ((U (t r.1)).map (hit M _ (t r.1 + o) (x i))) (U _) ≤ .ofReal η
  base : (∀ a (x : ℝ), low (a + x • O.Z) = low a + x • O.Z) ∧ ∀ a ∈ O.rows, ∀ x : ℝ, t (a + x • O.Z) = t a ∧ β (a + x • O.Z) = β a + x ∧ y (a + x • O.Z) = y a

theorem leak_rank_map_square_le {a' b' c' : Deg H} {s τ s' y y' : X.self.Ring} {U V : Submodule _ _} (m : s ∈ X.self.all.sec ↑(c - a) ∧ s' ∈ X.self.all.sec ↑(c' - a') ∧ y ∈ X.self.all.sec ↑(a' - a))
    (k : τ ∈ X.self.all.sec ↑(c - b) ∧ y' ∈ X.self.all.sec ↑(b' - b)) (e : c' + b = b' + c) (p : s' * y = y' * s) (q : τ * y' = y' * τ) :
    Rk ((U.map (hit M a a' y)).map (hit M a' c' s')) ((V.map (hit M b b' y')).map (hit M b' c' τ)) ≤ Rk (U.map (hit M a c s)) (V.map (hit M b c τ)) := by
  have up : y' ∈ X.self.all.sec ↑(c' - c) := sub_eq_sub_iff_add_eq_add.2 e ▸ k.2
  refine le_of_eq_of_le ?_ (Rk.map_le (hit M c c' y') ..)
  simp only [← Submodule.map_comp]
  refine congrArg₂ (fun f g => Rk (.map f U) (.map g V)) (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_) <;> simp only [LinearMap.comp_apply]
  · rw [sectionAction_sectionAction m.2.2 m.2.1, sectionAction_sectionAction m.1 up, p]
  rw [sectionAction_sectionAction k.2 (sub_eq_sub_iff_add_eq_add.2 (e.trans (add_comm b' c)) ▸ k.1), sectionAction_sectionAction k.1 up, q]

theorem exact_square {a' b' : Deg H} {s s' y y' : X.self.Ring} {U V : Submodule _ _} (m : s ∈ X.self.all.sec ↑(b - a) ∧ s' ∈ X.self.all.sec ↑(b' - a') ∧ y ∈ X.self.all.sec ↑(a' - a))
    (k : y' ∈ X.self.all.sec ↑(b' - b)) (p : s' * y = y' * s) : Rk ((U.map (hit M a a' y)).map (hit M a' b' s')) (V.map (hit M b b' y')) ≤ Rk (U.map (hit M a b s)) V := by
  refine le_of_eq_of_le ?_ (Rk.map_le (hit M b b' y') ..)
  simp only [← Submodule.map_comp]
  exact congrArg (fun f => Rk (.map f U) _) (LinearMap.ext fun x => (sectionAction_sectionAction m.2.2 m.2.1 x).trans (p ▸ (sectionAction_sectionAction m.1 k x).symm))

variable {g : ∀ j, M ⟶ W j}

theorem keeps_both {s} : ((g true).app a).hom.ker ⊓ ((g false).app a).hom.ker ≤ (((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker).comap (hit M a b s) := fun u i =>
  have k j (i : ((g j).app a).hom u = 0) := (map_sectionAction (b := b) (s := s) (g j) u).trans ((congrArg _ i).trans (map_zero _))
  ⟨k true i.1, k false i.2⟩

theorem Moves.both {y V} (k : Moves g η a b y) (le : ((g true).app a).hom.ker ⊓ ((g false).app a).hom.ker ≤ V) :
    Rk (((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker) (V.map (hit M a b y)) ≤ 3 * .ofReal η := by
  have back j : Rk (((g j).app b).hom.ker.comap (hit M a b y)) ((g j).app _).hom.ker ≤ .ofReal η :=
    (gauge_le Rk ((g j).app a).hom fun u i => ⟨(map_sectionAction (g j) u).symm.trans i, id⟩ : _ ≤ Rk (hit (W j) a b y).ker ⊥).trans (le_self_add.trans (k.side j))
  refine (Rk.triangle _ ((hit M a b y).range ⊓ _) _).trans ((add_le_add ((Rk.inf_self ..).trans_le ((Rk.mono_left le_top).trans (le_add_self.trans k.cover)))
    (?_ : _ ≤ .ofReal η + .ofReal η)).trans_eq (by ring))
  rw [← Submodule.map_comap_eq]
  exact (Rk.map_le ..).trans ((Rk.anti_right le).trans ((Rk.inf_inf ..).trans (add_le_add (back true) (back false))))

variable (g) in
noncomputable abbrev lack (G : Products.GradedSubmodules M) (a : Deg H) := Rk ⊤ (G.1 a ⊔ ((g true).app a).hom.ker ⊓ ((g false).app a).hom.ker)

theorem lack_le (G : Products.GradedSubmodules M) (s) : lack g G b ≤ off Rk (hit M a b s) + lack g G a := by
  refine (Rk.triangle ..).trans (add_le_add le_add_self ?_)
  rw [← Submodule.map_top, Rk.map_left]
  exact Rk.anti_right (sup_le ((G.2 _ _ _).trans (Submodule.comap_mono le_sup_left)) (keeps_both.trans (Submodule.comap_mono le_sup_right)))

set_option maxHeartbeats 1000000 in
theorem Source.exists_stock {O low k₀ o₀ U T t₀ t β y V} (S : Source O low k₀ o₀ g U T t₀ t β y w h n C η θ θ₂) {k : Deg H → ℕ} {ι : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (k a) → 𝕋.base.C}
    (beam : BaseSurjectionDatum ι (fun j a => ((g j).app a).hom.ker) U T O V) (fin : IsSlim M) (η0 : 0 ≤ η) (C0 : 0 ≤ C) (light : 4 * C * η ≤ 1) :
    Stock O low k₀ o₀ g (fun a b => (V (t a + (b - low a)) (t a + (b - low a) + β a • O.Z)).map (hit M _ b (y a))) h n C ((2 ^ (d + 1) + (d + 4)) * η) θ θ₂ := by
  generalize def' : (fun a b => (V (t a + (b - low a)) (t a + (b - low a) + β a • O.Z)).map (hit M _ b (y a))) = U'
  replace def' a {o b r u} (p : low a + o = b) (q : t a + o = r) (l : r + β a • O.Z = u) : U' a b = (V r u).map (hit M _ b (y a)) := by subst def' p q l; beta_reduce; rw [add_sub_cancel_left]
  have most {x : ENNReal} (i : ℕ) (l : x ≤ i * .ofReal η) (k : i ≤ 2 ^ (d + 1) + (d + 4)) : x ≤ .ofReal ((2 ^ (d + 1) + (d + 4)) * η) := by
    rw [ENNReal.ofReal_mul' η0]; grw [l, k]; norm_cast
  have pos : 0 ≤ (2 ^ (d + 1) + (d + 4)) * η := by positivity
  have few {i} (l : i ≤ d + 4) : i ≤ 2 ^ (d + 1) + (d + 4) := le_add_left l
  have cen (z : Scalar) s : s * z.1 = z * s := Subring.mem_center_iff.1 z.2 s
  have keeps j {a b s} : ((g j).app a).hom.ker ≤ ((g j).app b).hom.ker.comap (hit M a b s) := fun u (i : _ = _) => (map_sectionAction (g j) u).trans ((congrArg _ i).trans (map_zero _))
  have back {a b y} (k : Moves g η a b y) j : Rk (((g j).app b).hom.ker.comap (hit M a b y)) ((g j).app _).hom.ker ≤ .ofReal η :=
    (gauge_le Rk ((g j).app a).hom fun u i => ⟨(map_sectionAction (g j) u).symm.trans i, id⟩ : _ ≤ Rk (hit (W j) a b y).ker ⊥).trans (le_self_add.trans (k.side j))
  have ties {a o b} (m : a ∈ O.rows) (i : o ∈ [0, (d + 1 : ℝ)⁻¹ • h]) (e : low a + o = b) : IsNearIsoToQuotients ⊤ (U' a b) (fun j => ((g j).app _).hom.ker) (.ofReal ((2 ^ (d + 1) + (d + 4)) * η)) := by
    obtain ⟨mem, old, move⟩ := (S.ties a m).2 o i
    subst e; rw [def' a rfl rfl rfl]
    exact (((beam.row _ mem _ (S.ties a m).1 _ rfl).2.2.2 _ old).push _ (le_add_self.trans move.cover) (keeps ·) (back move)).mono (most 2 (by simp [two_mul]) (few (by omega)))
  have own {a} (m : a ∈ O.rows) : t a ∈ T ∧ Moves g η (t a + β a • O.Z) (low a) (y a) := by simpa only [add_zero] using ((S.ties a m).2 0 (.head _)).imp_right And.right
  have row {a} (m : a ∈ O.rows) j (i l : ℕ) (p : i ≤ n) (q : l ≤ 1) {b} (e : low a + i • k₀ + l • h = b) :
      (dm (socle (W j) b h) ≤ (2 ^ (d + 1) + (d + 4)) * η ∧ 2 * C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj b)) ≤ 1) ∧
        ∃ y : Fin (d + 1) → X.self.Ring, (∀ i, y i ∈ X.self.all.sec h) ∧ Rk (⨅ i, (hit (W j) b (b + h) (y i)).ker) ⊥ ≤ .ofReal ((2 ^ (d + 1) + (d + 4)) * η) := by
    obtain ⟨⟨x, deg, old⟩, _, z, z₀, z₁, -, -, moves⟩ := And.intro (S.windows a m h (by simp)) (S.moves a m)
    have here := moves i (by omega) l (by omega); have next := moves i (by omega) (l + 1) (by omega)
    rw [succ_nsmul, ← add_assoc, ← add_assoc] at next; rw [e] at here next
    replace old := old j i p l q
    have := most (d + 3) ((common_move (M := W j) deg _ here.mem).trans (by
      grw [(socle_le deg).2, old.1, le_add_self.trans (here.side j), le_self_add.trans (next.side j)]; exact le_of_eq (by push_cast; ring))) (few (by omega))
    refine ⟨⟨ENNReal.toReal_le_of_le_ofReal pos ((Rk.mono_left (socle_le deg).1).trans this), ?_⟩, _, deg, this⟩
    have _ := fin.onto (g j) (S.onto j) here.cv
    have long := ENNReal.toReal_le_add (Summit.Prime.StrongRankDescent.finite_of_off (here.side j)).2 (Rk.ne_top _ _) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal η0] at long
    linarith only [old.2, light, mul_le_mul_of_nonneg_left (show dm _ ≤ dm _ + η from long) C0]
  refine ⟨S.onto, fun j a m => ?_, fun a m => ⟨ties m (.head _) (add_zero _), ?_⟩, S.kills,
    fun j f a m b l k => (S.units j a m b l k).imp_right (.imp_right fun k => most 1 (by simpa using k) (few (by omega))), fun {f} a m b l k => ?_,
    fun a m => ⟨ties m (by simp) rfl, (row m false 0 1 n.zero_le le_rfl (by simp)).1, (row m false 0 0 n.zero_le zero_le_one (by simp)).2⟩, S.base.1, fun a m x z l δ δ0 θ θ0 => ?_⟩
  · obtain ⟨⟨x, deg, old⟩, _, z, z₀, z₁, ⟨step, -⟩, -, moves⟩ := And.intro (S.windows a m w (by simp)) (S.moves a m)
    replace moves i p := moves i p 0 (by simp); replace old i p := (old j i p 0 (by simp)).1
    simp only [zero_smul, add_zero] at moves old
    refine ⟨(x · * z), fun i => by simpa using X.self.all.mul (deg i) step, fun i p => ⟨most (2 ^ (d + 1) + 1) ((kos_times deg (moves i (by omega)).mem step).trans
      ((add_le_add (Finset.sum_le_card_nsmul _ _ (.ofReal η) fun U _ => ?_) (old i p)).trans_eq (by simp [add_one_mul]))) (by omega), (row m j i 0 p zero_le_one (by simp)).1⟩⟩
    have := (moves (i + U.card) (by have := card_finset_fin_le U; omega)).side j
    rwa [add_smul, add_smul, ← add_assoc, ← add_assoc, pow_add, mul_comm (z ^ i), mul_assoc] at this
  · obtain ⟨⟨mem, move⟩, c, z, z₀, z₁, ⟨-, p, q⟩, gen, moves⟩ := And.intro (own m) (S.moves a m)
    replace moves : Moves g η (t₀ a) (low a) (z₁ * z₀) := by simpa using moves 0 (by simp) 0 (by simp)
    have both : Rk (((g true).app (low a)).hom.ker ⊓ ((g false).app _).hom.ker) (U' a (low a)) ≤ .ofReal η + (.ofReal η + .ofReal η) := by
      refine (Rk.triangle _ ((hit M (t a + β a • O.Z) (low a) (y a)).range ⊓ _) _).trans (add_le_add ((Rk.inf_self ..).trans_le ((Rk.mono_left le_top).trans (le_add_self.trans move.cover))) ?_)
      rw [← Submodule.map_comap_eq, def' a (add_zero _) (add_zero _) rfl]
      exact (Rk.map_le ..).trans ((Rk.anti_right (beam.row _ mem _ (S.ties a m).1 _ rfl).2.1).trans ((Rk.inf_inf ..).trans (add_le_add (back move true) (back move false))))
    refine ⟨most 3 (both.trans_eq (by ring)) (few (by omega)), most 5 ((Rk.triangle ..).trans ((add_le_add (?_ : _ ≤ .ofReal η + .ofReal η)
      ((Rk.sup_sup ..).trans (add_le_add (Rk.self _).le ((Rk.self_inf ..).trans_le both)))).trans_eq (by ring))) (by have := Nat.one_le_two_pow (n := d + 1); omega)⟩
    refine (Rk.triangle ..).trans (add_le_add (le_add_self.trans moves.cover) ?_)
    rw [← Submodule.map_top, Rk.map_left]
    refine gen.trans' (Rk.anti_right (sup_le ?_ (keeps_both.trans (Submodule.comap_mono le_sup_right))))
    refine iSup₂_le fun x deg => ?_
    rintro _ ⟨v, -, rfl⟩
    obtain ⟨s, i, rfl⟩ := Tests.Filtration.exists_of deg
    refine Submodule.mem_sup_left ?_
    rw [sectionAction_sectionAction i moves.mem, Subring.coe_mul, mul_assoc, ← cen z₀, ← mul_assoc, ← sectionAction_sectionAction p (X.self.sec_le (le_of_eq (by push_cast; abel)) (X.self.all.mul q i))]
    exact mem_gen (Tests.Filtration.of_mem ..) _
  · obtain ⟨c, mem, σ, q, z, ⟨same, prod, deg⟩, ratio, ⟨clean, c₀, c₁, c₂, long, move⟩, sends⟩ := S.letters a m b l k
    obtain ⟨L, list⟩ : ∃ L, [(a, σ), (b, q)] = L := ⟨_, rfl⟩
    rw [list] at sends
    have key {b s} (l : b ∈ O.rows) (i : (b, s) ∈ L) (z : Scalar) (same : β b = β a) (prod : y b = z * y a) (deg : z.1 ∈ X.self.all.sec ↑(low b - t b - (low a - t a))) :
        Sends (U' b) ((2 ^ (d + 1) + (d + 4)) * η) ((V c (c + β a • O.Z)).map (hit M _ (c + (low a - t a)) (y a))) (low b) b (low b + (d + 1 : ℝ)⁻¹ • h) (s * z) := by
      obtain ⟨cv, x, div, k⟩ := sends _ i
      obtain ⟨⟨top, -, last⟩, here, first⟩ := And.intro ((S.ties b l).2 ((d + 1 : ℝ)⁻¹ • h) (by simp)) (own l)
      rw [same] at first last
      refine ⟨x, by rwa [show low b + (d + 1 : ℝ)⁻¹ • h - b = (d + 1 : ℝ)⁻¹ • h - (b - low b) by abel], fun i => ?_⟩
      obtain ⟨⟨m₁, l₁⟩, m₂, l₂⟩ := k i
      rw [def' b rfl rfl (congrArg (_ + · • O.Z) same), def' b (add_zero _) (add_zero _) (congrArg (_ + · • O.Z) same)]
      constructor <;> refine most 1 (le_trans ?_ (by simp : ENNReal.ofReal η ≤ _)) (few (by omega))
      · exact (exact_square ⟨by rwa [add_sub_add_right_eq_sub], mul_assoc (x i).1 s z ▸ X.self.sec_le (le_of_eq (by push_cast; abel)) (X.self.all.mul m₁ deg),
          X.self.sec_le (le_of_eq (by push_cast; abel)) (own m).2.mem⟩ last.mem
          (by rw [← cen (y b), prod]; simp only [Subring.coe_mul, mul_assoc])).trans ((beam.exact c mem _ top cv.2 _ m₁ _ (S.ties a m).1 _ _ rfl rfl).trans l₁)
      exact (exact_square ⟨by simpa using m₂, Summit.Model.Over.mem_step m₂ _, first.mem⟩ last.mem (cen ..)).trans
        ((beam.exact _ here _ top cv.1.congr _ (Summit.Model.Over.mem_step m₂ _) _ (S.ties a m).1 _ _ rfl rfl).trans l₂)
    subst list
    refine ⟨_, σ, _, _, ratio, ⟨clean.mono (𝟙 M) (fun _ _ => id) (by gcongr; exact le_mul_of_one_le_left η0 (le_add_of_le_of_nonneg (one_le_pow₀ one_le_two) (by positivity))), c₀.congr, ?_⟩,
      mul_one σ ▸ key m (.head _) 1 rfl (one_mul _).symm (X.self.all.one_mem_sub _), key l (.tail _ (.head _)) z same prod deg⟩
    obtain ⟨_, _, _⟩ := And.intro (fin c₁) (And.intro (fin c₂) (fin (own m).2.cv))
    have inj : dm (V c _ ⊓ (hit M (c + β a • O.Z) (c + (low a - t a)) (y a)).ker) ≤ η := ENNReal.toReal_le_of_le_ofReal η0 ((Rk.mono_left inf_le_right).trans (le_self_add.trans move))
    rw [def' a (add_zero _) (add_zero _) rfl]
    refine (ENNReal.toReal_mono (Rk.ne_top _ ⊥) ((Rk.map_left ..).trans_le (Rk.anti_right bot_le))).trans (show dm _ ≤ _ from ?_)
    linarith only [inj, long, show 0 ≤ (2 ^ (d + 1) + (d + 2)) * η by positivity, Products.Rough.dim_map_eq_sub_dim_inf_ker (hit M (c + β a • O.Z) (c + (low a - t a)) (y a)) (V c _), (beam.row _ mem _ (S.ties a m).1 _ rfl).2.2.1,
      (beam.row _ (own m).1 _ (S.ties a m).1 _ rfl).2.2.1]
  obtain ⟨⟨p, q, r⟩, mem, move⟩ := And.intro (S.base.2 a m x) (own m)
  filter_upwards [beam.base _ mem _ (S.ties a m).1 x z _ _ rfl rfl δ δ0 θ θ0] with f old i j
  obtain ⟨e, τ, s, narrow, den, num, near, le⟩ := old i j
  have eq : low (a + x • O.Z) = low a + x • O.Z := S.base.1 a x
  have new : s ∈ X.self.all.sec ↑(low (a + x • O.Z) + e - low a) := by convert num using 3; rw [eq]; abel
  rw [def' a (add_zero _) (add_zero _) rfl, def' (a + x • O.Z) (u := t a + β a • O.Z + x • O.Z) (add_zero _) ((add_zero _).trans p) (by rw [q]; module), r]
  exact ⟨e, τ, s, narrow, den, new, near, (leak_rank_map_square_le ⟨num, new, move.mem⟩ ⟨Summit.Model.Over.mem_step den _, by rw [eq, add_sub_add_right_eq_sub]; exact move.mem⟩ (by abel) (cen ..) (cen ..)).trans le⟩

end FormsAsCovers.Summit.Robustness.Compare
