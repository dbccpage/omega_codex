import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.LocalIsomorphismCharts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.RegularOnBall

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)

variable {P F Ω' C₀ α β γ : Type} [OpField F] [OpField Ω'] [OpField C₀] [Divisors P] [Fintype α] [Fintype β] [Fintype γ] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J J₀ : Site ↪ Site} {a b o : Deg H} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'}
  {Γ : Plane S φ T.reserved} {B : Prime.Ground} {A A' : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)}
  {Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter} {j : C₀ →+* Up Γ.E} {e : C₀ →+* UltraPower B.E tripleUltrafilter} {Q : Prime.Inner Y H A} {Θ : Prime.Strong.Acts N.splits.ring Y Q.n}
  {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} {M : GrMod (Y.all.deg H) (ModuleCat.{0} (UltraPower B.E tripleUltrafilter)ᵐᵒᵖ)}

abbrev subsOf (Z : Summit.Generic.Part M) : GradedSubmodules M := Summit.Strong.Defect.forth (CategoryTheory.CategoryStruct.id M) Z

omit [NeZero d] in
theorem subsOf_apply (Z : Summit.Generic.Part M) (c) : (subsOf Z).1 c = Z.row c := le_antisymm (by rintro _ ⟨v, -, rfl⟩; exact v.2) fun v m => ⟨⟨v, m⟩, trivial, rfl⟩

theorem koszul_subsOf [HasLengths M] (𝔹 : Axes (Y.all.deg H) d) (Z : Summit.Generic.Part M) (c) : Summit.Generic.koszul 𝔹 (Z.mod ⊥) c = .ofReal (submoduleKoszulLength 𝔹.cen 𝔹.h (subsOf Z) c) :=
  Summit.Strong.Defect.koszul_forth Z fun _ _ => ⟨Rk.eq_zero fun _ => id, Rk.eq_zero fun v _ => ⟨v, rfl⟩⟩

theorem koszul_odd (base : Prime.Strong.Base Θ W e) {C : Prime.Strong.Chart Θ N.splits.ring.subtype M} (full : C.IsFull) (f : Prime.Strong.Fresh Θ) (Z : Summit.Generic.Part W)
    {𝔹 : Axes (Y.all.deg H) d} (cen : ∀ i, ∃ z : Subring.center Y.Ring, Y.all.value (𝔹.x i) = z) (h : IsConvex 𝔹.h.1) (x : IsConvex (a - 𝔹.h).1) :
    Summit.Generic.koszul 𝔹 ((f.part N.splits.matrices C (base.up C Z)).mod ⊥) a = Summit.Generic.koszul 𝔹 (Z.mod ⊥) a := by
  refine (Summit.Strong.Defect.koszul_eq (Summit.Generic.Part.hom (Y := f.part N.splits.matrices C (base.up C Z)) (X := ⊥) (X' := f.part N.splits.matrices C (base.up C ⊥))
    le_rfl fun _ => bot_le) fun i l => ?_).trans ((f.koszul_eq N.splits.matrices full cen h x).trans ((base.same full (X := ⊥)).2 h x))
  have p : IsConvex (a + i • 𝔹.h).1 := by
    obtain ⟨i, rfl⟩ := Int.le.dest l
    exact (show a - 𝔹.h + i • 𝔹.h = a + (-1 + i : ℤ) • 𝔹.h by module) ▸ x.add (Prime.many h i)
  generalize a + i • 𝔹.h = c at p
  have one := (base.I.mul_proj splits_top (X := ⊥) (m := Q.n c) (T := 1) p).2 fun v (z : v = 0) => by simp [z]
  rw [one_mul] at one
  have two := (C.mul_proj N.splits.matrices (X := base.up C ⊥) (m := Q.n c) (T := 1) p).2 fun v m => by rw [← (base.mem_up C p v).1 m, one]; simp
  rw [one_mul] at two
  refine ⟨Rk.eq_zero ?_, Rk.eq_zero ?_⟩ <;> rintro ⟨_, v, m, rfl⟩ z
  · have k : v ∈ (f.part N.splits.matrices C (base.up C ⊥)).row c := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val z)
    rw [f.row_part _ _ p, two] at k
    obtain rfl : v = 0 := C.inj p (by simpa [funext_iff] using ((Prime.Strong.Rep.mem_fixed _).1 k).2)
    rfl
  exact ⟨⟨_, v, m, rfl⟩, rfl⟩

def germCostConst (d w : ℕ) : ℝ := 1 + 2 ^ (d + 1) * (1 + (d + 2) ^ w)

structure IsNearby (𝔹 : Axes (Y.all.deg H) d) (w : ℕ) (η : ℝ) (Z₀ Z : Summit.Generic.Part M) : Prop where
  near : ∀ t ∈ Finset.Icc (d + 2) (d + 1 + w), Rk (Z.row (t • 𝔹.h)) (Z₀.row _) + Rk (Z₀.row (t • 𝔹.h)) (Z.row _) ≤ .ofReal (germCostConst d w * η)
  koszul : ∀ t ∈ Finset.Icc (d + 2) w, Summit.Generic.koszul 𝔹 (Z.mod ⊥) (t • 𝔹.h) ≤ .ofReal (germCostConst d w * η)

omit [NeZero d] in
theorem IsInside.isInside_nsmul_sub_nsmul {h : Deg H} (inside : IsInside h) {s t : ℕ} (lt : s < t) : IsInside (t • h - s • h) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt lt
  exact (show h + t • h = (s + t + 1) • h - s • h by module) ▸ inside.add (Prime.many inside.isConvex t)

theorem Gives.germ_koszulLength_le [HasLengths M] {C : Prime.Strong.Chart ((Sites.inner R).acts N.splits J₀) N.splits.ring.subtype M} {𝓢 : Subring (Up Γ.E)} {loc : 𝓢 →+* _} {x U Z n}
    {g : Sites.Germ Γ R (a := a) x} (h : Gives C loc g U Z n) {𝔹 : Axes (Y.all.deg H) d} {y : Fin (d + 1) → Subring.center Y.Ring} (mem : ∀ i, (y i).1 ∈ Y.all.sec 𝔹.h)
    (axes : ∀ i, 𝔹.x i = Y.all.of 𝔹.h (y i)) (cv : IsConvex 𝔹.h.1) (inside : IsInside (b - a)) {η : ℝ} (pos : 0 ≤ η) (le : Summit.Generic.koszul 𝔹 (Z.mod ⊥) b ≤ .ofReal η) :
    n * genericSpanFlaw (Sites.inner R) U x y 𝔹.h b ≤ η := by
  rw [koszul_subsOf, ENNReal.ofReal_le_ofReal_iff pos, show 𝔹.cen = (Y.all.cen 𝔹.h <| y ·) from funext fun i => Subtype.ext (axes i)] at le
  exact (h.flaw inside cv mem).trans_le le

namespace Likeness
variable (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := e) (Q := Q) (Θ := Θ) (J₀ := J₀)) {C : Prime.Strong.Chart Θ N.splits.ring.subtype M}

omit [NeZero d] in
theorem isTame {Z} (h : (C.along ℓ.acts).IsOver e Z) {𝓣} (le : e.range ≤ 𝓣) : C.IsTame N.splits.matrices 𝓣 Z := fun c p => by
  obtain ⟨⟨G, eq⟩, U, val⟩ := And.intro (h p) (Prime.Inner.exists_low (X := (ℓ.hom.app c).map A.ι) (ℓ.mem' p))
  obtain ⟨w, reg, -⟩ := Mx.regular (U * G)
  obtain ⟨idem, spans⟩ := C.proj_spec N.splits.matrices Z p
  have same : Mx.img ((U * G * w).map e) = Mx.img ((C.proj N.splits.matrices Z p).map N.splits.ring.subtype) := by
    rw [img_map_eq e (le_antisymm (Mx.img_le_img.2 ⟨w, rfl⟩) (Mx.img_le_img.2 ⟨_, reg.symm⟩)), Matrix.map_mul, val, img_mul_closure eq, spans, ← Submodule.map_comp]
    exact congrArg (fun f => Rk.closure ((Z.row c).map f)) (LinearMap.ext fun v => (ℓ.acts.back C p v).symm)
  have key {x y : Matrix (Fin (Q.n c)) (Fin (Q.n c)) (UltraPower B.E tripleUltrafilter)} (i : x * x = x) (l : Mx.img y ≤ Mx.img x) : x * y = y := by
    obtain ⟨z, rfl⟩ := Mx.img_le_img.1 l; rw [← mul_assoc, i]
  exact ⟨(U * G * w).map fun x => ⟨e x, le ⟨x, rfl⟩⟩, key (x := (U * G * w).map e) (by rw [← Matrix.map_mul, ← Matrix.mul_assoc, reg]) same.ge, key (by rw [← Matrix.map_mul, idem]) same.le⟩

set_option maxHeartbeats 800000 in
theorem exists_nearby [HasLengths M] {𝓢 : Subring (Up Γ.E)} {loc : 𝓢 →+* N.splits.ring} (ring : IsLocalRing (N := N) loc Φ) (pencils : Γ.HasPencils)
    (full : ∀ b : Deg H, IsConvex b.1 → T.Full L (b + o)) (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)) (fit : IsFit L T) (start : IsConvex o.1) (whole : C.IsFull)
    (θ : Prime.Strong.Pole Y.all H) (pole : θ.Inverts M) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • θ.g).1) (holds : Sites.Holds Γ R j)
    (tame : ∀ z, e z ∈ Set.range A.ι) (stable : ∀ (γ : 𝔖) z, γ • e z ∈ e.range) (room : ¬(Set.range J₀)ᶜ.Countable) {Z₀} {sub : Sites.Sub Γ R j} (odd : ∀ s, IsOdd (C.along ℓ.acts) Φ Z₀ sub s)
    {𝔹 : Axes (Y.all.deg H) d} (inside : IsInside 𝔹.h) {w : ℕ} {η : ℝ} (pos : 0 < η) (flaws : ∀ t ∈ Finset.Icc 1 w, Summit.Generic.koszul 𝔹 (Z₀.mod ⊥) (t • 𝔹.h) ≤ .ofReal η) :
    ∃ (Z : _) (x : _) (g : Sites.Germ Γ R (a := (d + 1) • 𝔹.h) x), Shuts θ Z ∧ (∀ 𝓣 ≥ e.range, C.IsTame N.splits.matrices 𝓣 Z) ∧ IsNearby 𝔹 w η Z₀ Z ∧
      ∃ n > 0, ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, U.Countable → Gives (C.along ℓ.acts) loc g U Z n := by
  obtain rfl : Φ.comp j = e := RingHom.ext ℓ.val
  obtain ⟨Z, x, g, shuts, low, first, later, gives⟩ := exists_giving (C.along ℓ.acts) ring pencils full ample fit start (Prime.Strong.Chart.IsFull.along whole _) θ pole eff holds ℓ.comp tame room Z₀ sub
    (Prime.many inside.isConvex (d + 1)) ((Finset.Icc (d + 2) (d + 1 + w)).image (· • 𝔹.h)) (odd _) (Finset.forall_mem_image.2 fun t m => inside.isInside_nsmul_sub_nsmul (Finset.mem_Icc.1 m).1) pos
  simp only [koszul_subsOf, ENNReal.ofReal_le_ofReal_iff pos.le] at flaws
  have step (t) (le : t ≤ w) : ex ((subsOf Z₀).1 ((d + 1 + t) • 𝔹.h)) ((subsOf Z).1 _) ≤ (d + 2) ^ t * η := by
    induction t with
    | zero => rw [subsOf_apply, subsOf_apply, pow_zero, one_mul]; exact ENNReal.toReal_le_of_le_ofReal pos.le first
    | succ t h =>
      have : 1 ≤ (d + 2 : ℝ) ^ t := one_le_pow₀ (by norm_cast; omega)
      grw [ex_step (𝔸 := 𝔹) (a := (d + 1 + t) • 𝔹.h) (V := (subsOf Z).1 _) _ (by module) fun _ => (subsOf Z).2 _ _ _, h (by omega),
        show (d + 1 + t) • 𝔹.h - d • 𝔹.h = (t + 1) • 𝔹.h by module, flaws _ (by simpa), pow_succ]
      nlinarith
  have near (t) (m : t ∈ Finset.Icc (d + 2) (d + 1 + w)) : ex ((subsOf Z).1 (t • 𝔹.h)) ((subsOf Z₀).1 _) + ex ((subsOf Z₀).1 (t • 𝔹.h)) ((subsOf Z).1 _) ≤ (1 + (d + 2) ^ w) * η := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le (Finset.mem_Icc.1 m).1)
    have le : t ≤ w := Nat.le_of_add_le_add_left (Finset.mem_Icc.1 m).2
    grw [step t le, subsOf_apply, subsOf_apply, show ex (Z.row _) _ ≤ η from ENNReal.toReal_le_of_le_ofReal pos.le (later _ (Finset.mem_image_of_mem _ m)), add_mul 1, one_mul]
    gcongr; norm_cast; omega
  refine ⟨Z, x, g, shuts, fun _ => ℓ.isTame (low stable), ⟨fun t m => ?_, fun t m => ?_⟩, gives⟩
  · have fin (U V : Submodule (UltraPower B.E tripleUltrafilter)ᵐᵒᵖ (M.obj (t • 𝔹.h))) : Rk U V = .ofReal (ex U V) := (ENNReal.ofReal_toReal (Gauge.ne_top _ U V)).symm
    have : (1 : ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ one_le_two
    grw [fin, fin, ← ENNReal.ofReal_add (ex_nonneg ..) (ex_nonneg ..), ← subsOf_apply, ← subsOf_apply, near t m, germCostConst, ← this]
    gcongr ENNReal.ofReal (?_ * _); linarith
  rw [Finset.mem_Icc] at m
  grw [koszul_subsOf, koszulDefect_le_add_of_subspaceDist_le (U := subsOf Z₀) (δ := (1 + (d + 2) ^ w) * η) fun i l => by rw [← add_nsmul]; exact near _ (Finset.mem_Icc.2 (by omega)),
    flaws t (Finset.mem_Icc.2 (by omega)), germCostConst]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement.Likeness
