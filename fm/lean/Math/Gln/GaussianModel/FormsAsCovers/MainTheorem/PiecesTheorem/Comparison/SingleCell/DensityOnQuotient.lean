import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.SubmodulePreimage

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
open Summit.Generic (Scale)
variable {P F Ω' ι : Type} [OpField F] [OpField Ω'] [Divisors P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d] [NeZero n] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {a b o : Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A)
  {𝓢 : Subring (Up Γ.E)} (loc : 𝓢 →+* N.splits.ring) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter)
variable {Γ N loc} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {C₀ : Type} [OpField C₀] {j : C₀ →+* Up Γ.E}
  {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} {J : Site ↪ Site}
open scoped Matrix

local notation "𝐞" => Variety.emb (Up (Model.Over.C Y)) (Up F)

theorem mulVec_within {α β : Type} [Fintype β] {S : Subring C₀} {m : Matrix α β C₀} {v : β → C₀} (p : ∀ r c, m r c ∈ S) (q : ∀ c, v c ∈ S) (r) : (m *ᵥ v) r ∈ S :=
  S.sum_mem fun c _ => S.mul_mem (p r c) (q c)

theorem mulVec_same {α β γ : Type} [Fintype γ] (m : Matrix α γ C₀) (m' : Matrix β γ C₀) (v r r') (e : ∀ s, m r s = m' r' s) : (m *ᵥ v) r = (m' *ᵥ v) r' := congrArg (· ⬝ᵥ v) (funext e)

namespace Likeness

variable {Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter} {e : C₀ →+* UltraPower B.E tripleUltrafilter} {Q : Prime.Inner Y H A} {σ : Type} [Fintype σ]

section

variable {𝔸 : Prime.Strong.Acts N.splits.ring Y Q.n} (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := e) (Q := Q) (Θ := 𝔸) (J₀ := J)) (base : Prime.Strong.Base 𝔸 W e) (p : IsConvex a.1)

theorem hom_inv_apply (v) : (ℓ.hom.app a).map A.ι *ᵥ (ℓ.inv.app a).map A.ι *ᵥ (e ∘ base.I.ι p v) = e ∘ base.I.ι p v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ℓ.hom_inv p]
  simpa [Tests.Filtration.of_one, W.act_one] using! (ℓ.scalar base (z := 1) p p (Y.all.one (by simp)) v).symm

set_option maxHeartbeats 1600000 in
theorem row_eq (holds : Sites.Holds Γ R j) (full : base.I.IsFull) {Z : Summit.Generic.Part W} {m : Matrix σ (Fin (k a)) (Up Γ.E)} (mem : ∀ r c, m r c ∈ j.range)
    (row : ∀ v, v ∈ Z.row a ↔ m.map Φ *ᵥ ((R a p).V.map 𝐞).map N.Φ *ᵥ (ℓ.inv.app a).map A.ι *ᵥ (e ∘ base.I.ι p v) = 0) : (ℓ.coords base).row holds p Z = cutRow Γ (R a p) m := by
  have val {α β : Type} (x : Matrix α β (Up F)) : (Γ.lift x).map Φ = x.map N.Φ := Matrix.ext fun _ _ => ℓ.comp _
  have frame (v) : (fun r => e ((ℓ.coords base).frame holds p v ⟨(), r⟩)) = ((R a p).V.map 𝐞).map N.Φ *ᵥ (ℓ.inv.app a).map A.ι *ᵥ (e ∘ base.I.ι p v) := funext fun r => by
    rw [← ℓ.val, Coords.frame_apply, Φ.map_mulVec, val, ← ℓ.map_low p]
    exact congrArg (Matrix.mulVec _ · r) (funext fun i => (ℓ.val _).trans (e.map_mulVec (ℓ.low p) (base.I.ι p v) i))
  have first (y) : (ℓ.inv.app a).map A.ι *ᵥ (ℓ.hom.app a).map A.ι *ᵥ y = ((R a p).U.map 𝐞).map N.Φ *ᵥ ((R a p).P.map 𝐞).map N.Φ *ᵥ ((R a p).V.map 𝐞).map N.Φ *ᵥ y := by
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.map_mul]
    rw [ℓ.inv_hom p, ← Sites.Row.mat_one]; exact congrArg (· *ᵥ y) (Sites.ι_act R (.one p))
  have second (y) : ((R a p).V.map 𝐞).map N.Φ *ᵥ ((R a p).U.map 𝐞).map N.Φ *ᵥ y = ((R a p).P.map 𝐞).map N.Φ *ᵥ y := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, Sites.Row.inv]
  have idem (y) : ((R a p).P.map 𝐞).map N.Φ *ᵥ ((R a p).P.map 𝐞).map N.Φ *ᵥ y = ((R a p).P.map 𝐞).map N.Φ *ᵥ y := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]; exact congrArg (Matrix.map · N.Φ *ᵥ y) (one_idem (R a p))
  have iff (w : (Σ _ : Unit, Fin (k a)) → C₀) : cutRows Γ (R a p) m *ᵥ (j ∘ w) = 0 ↔
      m.map Φ *ᵥ (fun r => e (w ⟨(), r⟩)) = 0 ∧ ((R a p).P.map 𝐞).map N.Φ *ᵥ (fun r => e (w ⟨(), r⟩)) = fun r => e (w ⟨(), r⟩) := by
    refine (mem_cutRow (v := j ∘ w)).trans (and_congr ?_ ?_) <;>
      refine funext_iff.trans (.trans (forall_congr' fun r => (AddMonoidHomClass.isometry_of_norm Φ (norm_hom Φ)).injective.eq_iff.symm.trans ?_) funext_iff.symm) <;>
      simp only [Φ.map_mulVec, Function.comp_def, ℓ.val, val, Pi.zero_apply, map_zero]
    all_goals rfl
  refine widen_eq (cutRows_mem holds.bounds mem) fun w => .trans ⟨?_, fun ⟨zero, fix⟩ => ?_⟩ (iff w).symm
  · rintro ⟨v, k, rfl⟩
    rw [frame]; refine ⟨(row v).1 k, ?_⟩
    rw [← ℓ.hom_inv_apply base p v, first, second, idem]
  have const (c) : N.Φ (𝐞 c) ∈ e.range := (holds.bounds.const c).imp fun _ k => (ℓ.val _).symm.trans ((congrArg Φ k).trans (ℓ.comp _))
  choose y eq using fun r => show ((ℓ.hom.app a).map A.ι *ᵥ ((R a p).U.map 𝐞).map N.Φ *ᵥ fun r => e (w ⟨(), r⟩)) r ∈ e.range from
    mulVec_within (m := (ℓ.hom.app a).map A.ι) (ℓ.mem' p) (mulVec_within (m := ((R a p).U.map 𝐞).map N.Φ) (fun _ _ => const _) fun _ => e.mem_range_self _) r
  obtain ⟨v, spec⟩ := full p y
  have one := Y.all.one_mem_sub a
  have unit : ((base.T a a 1).map (Subring.subtype ⊤)).map e = (ℓ.hom.app a).map A.ι * (ℓ.inv.app a).map A.ι := by
    rw [← Matrix.map_mul, ℓ.hom_inv p]
    exact (base.eq p p one).trans (ℓ.same p p one ▸ (Q.gives N.splits J p p one).trans (congrArg (Q.act a a · |>.map A.ι) (funext fun _ => map_one (moveHom J))))
  have back : ((R a p).V.map 𝐞).map N.Φ *ᵥ (ℓ.inv.app a).map A.ι *ᵥ (e ∘ base.I.ι p v) = fun r => e (w ⟨(), r⟩) := by
    rw [spec, show e ∘ (_ *ᵥ y) = _ from funext (e.map_mulVec _ _), unit, ← Matrix.mulVec_mulVec, show e ∘ y = _ from funext eq]
    simp only [first, second, fix]
  exact ⟨v, (row v).2 (back ▸ zero), funext fun r => (AddMonoidHomClass.isometry_of_norm e (norm_hom e)).injective (congrFun ((frame v).trans back) r.2)⟩

end

set_option maxHeartbeats 800000 in
theorem row_slot {u : ι → Deg H} {cv : ∀ j, IsConvex (u j).1} (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := e) (Q := Q.sum N.splits cv) (Θ := (Q.acts N.splits J).sum u) (J₀ := J))
    (base : Prime.Strong.Base (Q.acts N.splits J) W e) (p : IsConvex a.1) (holds : Sites.Holds Γ R j) (full : base.I.IsFull) {j₀} {M : Y.Mod H} {L' : Flat fun _ => M} {c}
    (R' : N.Row L' c (Q.n (a + u j₀))) {Z : Matrix (Fin (Q.n (a + u j₀))) (Fin (k a)) (Up F)} (fix : R'.one * Z = Z)
    (natural : ∀ r s, A.ι (ℓ.hom.app a ((Prime.label fun j => Q.n (a + u j)).symm ⟨j₀, r⟩) s) = N.Φ ((R'.U.map 𝐞 * Z * (R a p).V.map 𝐞 : Matrix _ (Fin (k a)) _) r s))
    {V : Summit.Generic.Part W} {m : Matrix σ (Fin (Q.n (a + u j₀))) (Up Γ.E)} (mem : ∀ r c, (m * Γ.lift Z : Matrix σ (Fin (k a)) _) r c ∈ j.range)
    (row : ∀ v, v ∈ V.row (a + u j₀) ↔ m.map Φ *ᵥ (R'.V.map 𝐞).map N.Φ *ᵥ (e ∘ base.I.ι (a := a + u j₀) (p.add (cv j₀)) v) = 0) :
    (ℓ.coords (base.sum cv)).row holds p (slotPart u j₀ V) = cutRow Γ (R a p) (m * Γ.lift Z) := by
  refine ℓ.row_eq _ p holds (Prime.Strong.Chart.IsFull.sum full cv) mem fun v => (row (v j₀)).trans (Eq.congr_left ?_)
  have slot : e ∘ base.I.ι (a := a + u j₀) (p.add (cv j₀)) (v j₀) =
      (R'.U.map 𝐞 * Z * (R a p).V.map 𝐞 : Matrix _ (Fin (k a)) _).map N.Φ *ᵥ (ℓ.inv.app a).map A.ι *ᵥ (e ∘ (base.sum cv).I.ι p v) := funext fun r =>
    (congrArg e (FormsAsCovers.Summit.Prime.Strong.flatten_apply (fun j => base.I.ι (a := a + u j) (p.add (cv j)) (v j)) j₀ r)).symm.trans ((congrFun (ℓ.hom_inv_apply (base.sum cv) p v)
      ((Prime.label fun j => Q.n (a + u j)).symm ⟨j₀, r⟩)).symm.trans
      (mulVec_same ((ℓ.hom.app a).map A.ι) ((R'.U.map 𝐞 * Z * (R a p).V.map 𝐞 : Matrix _ (Fin (k a)) _).map N.Φ) _ _ r (natural r)))
  rw [slot]; generalize (ℓ.inv.app a).map A.ι *ᵥ (e ∘ (base.sum cv).I.ι p v) = y
  rw [Matrix.map_mul (L := m), ← Matrix.mulVec_mulVec, show (Γ.lift Z).map Φ = Z.map N.Φ from Matrix.ext fun _ _ => ℓ.comp _]
  refine congrArg _ ?_
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, Sites.Row.inv]
  exact congrArg (fun x => (x * (R a p).V.map 𝐞 : Matrix _ (Fin (k a)) _).map N.Φ *ᵥ y) fix

end Likeness

theorem Mirrors.comap {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} [Algebra ℚ C₀] (f : ∀ a, M.obj a →ₗ[C₀ᵐᵒᵖ] M'.obj a)
    (comm : ∀ {a b x}, x ∈ Y.all.deg H (b - a) → ∀ v, f b ((M.act a b x).hom v) = (M'.act a b x).hom (f a v)) {U V : Summit.Generic.Part M} {U' V' : Summit.Generic.Part M'}
    (low : ∀ a, U.row a = (U'.row a).comap (f a)) (high : ∀ a, (V.row a).map (f a) = V'.row a) {l η ω c} {Q : Summit.Strong.Rounded Y l η ω} (h : Mirrors Q c V' U' b) :
    Mirrors Q c V U b := fun α β _ _ p q x mem => (h p q x mem).trans <| congrArg _ <| by
  classical
  replace mem (i j) : x i j ∈ Y.all.deg H (q j + b - (p i + b)) := by simpa using mem i j
  have swap : Summit.Generic.matrix M' (p · + b) (q · + b) x ∘ₗ .piMap (fun r => f (p r + b)) = .piMap (fun r => f (q r + b)) ∘ₗ Summit.Generic.matrix M (p · + b) (q · + b) x :=
    LinearMap.ext fun v => funext fun r => by simp [Summit.Generic.matrix, comm (mem _ _)]
  have onto : (Submodule.pi .univ fun r => V'.row (p r + b)) = (Submodule.pi .univ fun r => V.row (p r + b)).map (.piMap fun r => f (p r + b)) :=
    SetLike.coe_injective (.trans (by simp only [← high]; rfl) (Set.piMap_image_univ_pi (fun r => f (p r + b)) fun r => V.row (p r + b)).symm)
  rw [Transport.Frame.gauge_eq, Transport.Frame.gauge_eq, Prime.rank_mod _ _ _ _ mem, Prime.rank_mod _ _ _ _ mem, onto, ← Submodule.map_comp, swap, Submodule.map_comp, Rk.map_left]
  simp only [low]; rfl

variable {M : Y.Mod H} {L' : Flat fun _ => M} {κ : Type} {𝒰 : Ultrafilter κ} {m p : κ → ℝ}

variable (T L') in
def IsWorthy (h o z z' : Deg H) (q : ℕ) (τ : κ → Transport.Test H) (ray : IsRay 𝒰 m p) (shows : (∀ a, Submodule Y.flat.Cᵐᵒᵖ (L'.mod.obj a)) → Prop) (x η δ : ℝ) : Prop :=
  ∀ ⦃D : Set Site⦄, D.Countable → ∃ J : Site ↪ Site, .range J ⊆ Dᶜ ∧ ∀ U : GradedSubmodules (moved (J.trans T.free) L'), shows U.1 → ∀ ⦃ω⦄, Tendsto ω (nhdsWithin 0 (.Ioi 0)) (nhds 0) → ∀ᶠ i in 𝒰,
    ∀ Q : Summit.Strong.Rounded Y (long h 0 z z' m p i) η ω,
      Mirrors (M := moved (J.trans T.free) L') Q (ray.weight i) ⊤ ⟨U.1, fun a b x _ => U.2 a b x⟩ (q • h + o) → |x - τ i Q.chi| ≤ δ

set_option maxHeartbeats 1600000 in
theorem IsAdmissibleSetting.IsDensityFrom.isWorthy {h z z' : Deg H} {e y} {bed : IsAdmissibleSetting h 0 z z' e Γ R j y} {τ q C ν η} {ray : IsRay 𝒰 m p} (dense : bed.IsDensityFrom q τ ray C ν)
    (whole : ∀ i, ∃ u v : ℕ, m i + p i = u ∧ m i = v) (f : ∀ a, L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] L'.mod.obj a) (onto : ∀ a, Function.Surjective (f a))
    (comm : ∀ {a b : Deg H} {s}, s ∈ Y.wideSec ↑(b - a) → ∀ v, f b (Free.act L a b s v) = Free.act L' a b s (f a v)) {U V : {Z : Sites.Sub Γ R j // Z.IsSteady bed.round}} (le : U ≤ V)
    (pos : 0 < η) (flaws : ∀ t ∈ Finset.Icc 1 (measureCount d q), U.1.scalarKoszulHomology bed.round y t ≤ η ∧ V.1.scalarKoszulHomology bed.round y t ≤ η)
    (top : ∀ t : ℕ, Γ.Nears (fun _ => (R _ (Prime.many bed.round t)).1.1) (Sites.family T L (t • h) o ⊤) (V.1.row (Prime.many bed.round t)) η) {shows : _ → Prop}
    (carry : ∀ Z : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L'.mod.obj a), shows Z → ∀ t ∈ Finset.Icc q (measureCount d q),
      Γ.Nears (fun _ => (R _ (Prime.many bed.round t)).1.1) (Sites.family T L (t • h) o fun a => (Z a).comap (f a)) (U.1.row (Prime.many bed.round t)) η) :
    IsWorthy T L' h o z z' q τ ray shows (ν 1 V U) η (C * η) := fun D few => (dense.worth le pos flaws few).imp fun J => .imp_right fun worth Z shown ω lim => by
  choose _ _ whole using whole
  replace comm {a b : Deg H} {x} (k : x ∈ Y.all.deg H (b - a)) (v : L.mod.obj a) :
      f b (((moved (J.trans T.free) L).act a b x).hom v) = ((moved (J.trans T.free) L').act a b x).hom (f a v) := by
    obtain ⟨s, sec, rfl⟩ := Tests.Filtration.exists_of k
    rw [moved_act _ L sec (add_sub_cancel ..), moved_act _ L' sec (add_sub_cancel ..)]; refine comm ?_ v
    rw [left_trans]; exact (fresh_left (T := T) (J := J) Set.countable_empty (by simp) sec).wide
  let Z' := subs (L := L) (J := J.trans T.free) (fun a => (Z.1 a).comap (f a)) fun a b s sec v k => by
    rw [Submodule.mem_comap, ← moved_act _ L sec (add_sub_cancel ..)]
    exact (congrArg (· ∈ Z.1 b) (comm (a := a) (b := b) (x := Y.all.of (b - a) s) (Tests.Filtration.of_mem ..) v)).mpr (GradedSubmodules.act_mem Z k b (Y.all.of (b - a) s))
  refine (worth Z' ⊤ (fun t k => (eventually_torsion (J := J) (b := q • h + o) ray bed.fit bed.legs bed.round (Divisors.add_mem (Prime.many bed.round q) bed.start) whole pos
    (Finset.mem_Icc.1 k).1).mono fun i => le_trans (mul_le_mul_of_nonneg_left (relLength_mono₂ (V := L.mod.obj _) le_rfl bot_le) (ray.weight i).coe_nonneg)) le_top
    (fun t k => carry _ shown t (Finset.mem_Icc.2 ⟨k.2, (Finset.mem_Icc.1 k.1).2⟩)) (fun t _ => top t) lim).mono fun i near Q mirrors => ?_
  simpa only [Units.val_one, Int.cast_one, one_mul] using near Q (Mirrors.comap (M := moved (J.trans T.free) L) (M' := moved (J.trans T.free) L') f comm (U := part Z') (V := part ⊤)
    (fun _ => rfl) (fun a => (Submodule.map_top _).trans (LinearMap.range_eq_top.2 (onto a))) mirrors) 1

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
