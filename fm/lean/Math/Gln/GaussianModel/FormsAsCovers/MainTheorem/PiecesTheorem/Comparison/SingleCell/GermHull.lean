import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.SumOfTwistsGerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.Columns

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
variable {P F Ω' C₀ κ α β : Type} [OpField F] [OpField Ω'] [OpField C₀] [Divisors P] [Fintype κ] [DecidableEq κ] [Fintype α] [Fintype β] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J₀ : Site ↪ Site} {a b o : Deg H} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'}
  {Γ : Plane S φ T.reserved} {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {x : Fin (k a) → Op A.L}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} (UltraPower B.E tripleUltrafilter)ᵐᵒᵖ)} (C : Prime.Strong.Chart ((Sites.inner R).acts N.splits J₀) N.splits.ring.subtype M) {𝓢 : Subring (Up Γ.E)}
  (loc : 𝓢 →+* N.splits.ring) {Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter}
local notation "Ω" => UltraPower (Prime.Ground.E B) tripleUltrafilter
local notation "𝐞" => emb (Up (Model.Over.C Y)) (Up F)
variable {loc} (ring : IsLocalRing (N := N) loc Φ) (pencils : Γ.HasPencils) (clears : T.Clears) (full : ∀ b : Deg H, IsConvex b.1 → T.Full L (b + o))
  (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)) (fit : IsFit L T) (start : IsConvex o.1) (whole : C.IsFull) (Θ : Prime.Strong.Pole Y.all H)
  (pole : Θ.Inverts M) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • Θ.g).1)
include ring pencils full ample fit start whole pole eff

def Spreads {C₀ : Type} [OpField C₀] {j : C₀ →+* Up Γ.E} {x : Fin (k a) → Op A.L} (g : Sites.Germ Γ R x) (U : Set Site) (n : ℕ) (Z : Summit.Generic.Part M) (sub : Sites.Sub Γ R j)
    (s : Finset (Deg H)) (ε : ℝ) : Prop := ∃ X, Unfolds g U n X ∧ ∀ c ∈ s, ∀ q : IsConvex c.1,
  xs (hullOf Γ R U g.row q X) (sub.row q) ≤ ε ∧ Rk (Z.row c) ⊥ ≤ .ofReal (mass (hullOf Γ R U g.row q X))

set_option maxHeartbeats 2400000 in
theorem exists_spreading [NeZero d] {j : C₀ →+* Up Γ.E} (holds : Sites.Holds Γ R j) (comp : ∀ z, Φ (Prime.Yoneda.up Γ.j z) = N.Φ z) (tame : ∀ z, Φ (j z) ∈ Set.range A.ι) (room : ¬(Set.range J₀)ᶜ.Countable)
    (Z₀ : Summit.Generic.Part M) (sub : Sites.Sub Γ R j)
    (row : IsConvex a.1) (s : Finset (Deg H)) (odd : IsOdd C Φ Z₀ sub (insert a s)) (inside : ∀ c ∈ s, IsInside (c - a)) {ε : ℝ} (pos : 0 < ε) :
    ∃ (Z : _) (x : _) (g : Sites.Germ Γ R (a := a) x), Shuts Θ Z ∧ ((∀ (γ : 𝔖) z, γ • Φ (j z) ∈ (Φ.comp j).range) → C.IsOver (Φ.comp j) Z) ∧
      Rk (Z₀.row a) (Z.row a) ≤ .ofReal ε ∧ (∀ c ∈ s, Rk (Z.row c) (Z₀.row c) ≤ .ofReal ε) ∧
      ∃ n > 0, ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, U.Countable → Gives C loc g U Z n ∧ Spreads g U n Z sub s ε := by
  classical
  have conv (c : s) : IsConvex c.1.1 := sub_add_cancel c.1 a ▸ (inside c c.2).isConvex.add row
  obtain ⟨_, V, few, ⟨⟨one, β, _, z, rfl⟩, U, 𝒵, count, stable, same⟩, close, trim⟩ := sub.exists_trim holds row conv .univ (fun c _ => (inside c c.2).isConvex) pos
  obtain ⟨z, e⟩ : ∃ y : Matrix _ (β ⊕ Unit) C₀, Mx.img (y.map j) = Mx.img (z.map j) := ⟨z.fromCols 0, by simp [Matrix.fromCols_map, Mx.img_fromCols]⟩
  rw [← e] at one same close trim
  choose G val using fun r l => show charted R Φ row (z.map j) r l ∈ A.ι.toRingHom.range by
    rw [charted, Matrix.mul_apply]; exact Subring.sum_mem _ fun _ _ => Subring.mul_mem _ (N.const _) (tame _)
  replace val : (Matrix.of G).map A.ι = charted R Φ row (z.map j) := Matrix.ext val
  replace one : Γ.lift (R a row).one * (z.map j).submatrix (⟨(), ·⟩) id = (z.map j).submatrix (⟨(), ·⟩) id :=
    Matrix.ext_iff_mulVec.2 fun v => (Matrix.mulVec_mulVec ..).symm.trans (one _ ⟨v, rfl⟩)
  obtain ⟨e, x, g, units, eq, fold, off, V₀, c₀, unfolds⟩ := Sites.exists_columns (.inr ()) comp row val one count stable same
  obtain ⟨γ, moved, odd⟩ : ∃ γ, (∀ r l, Lies (N.site '' .range J₀)ᶜ ((Sites.inner R).turn γ (A.ι (G r l)))) ∧ ∀ c ∈ insert a s, ∀ p : IsConvex c.1,
      ∃ z : Matrix _ (Σ _ : Unit, Fin (k c)) _, Mx.img z = sub.row p ∧ Mx.img ((charted R Φ p z).map ((Sites.inner R).turn γ)) = Rk.closure ((Z₀.row c).map (C.ι p)) := by
    obtain ⟨γ₀, odd⟩ := odd
    choose y spans img out using fun c : {c : (insert a s : Finset _) // IsConvex c.1.1} => odd c.1 c.1.2 c.2
    choose W cW lW fixed using fun c => (Sites.inner R).exists_sites (X := (charted R Φ _ (y c)).map ((Sites.inner R).turn γ₀)) (out c)
    obtain ⟨γ, fix, moved⟩ := (Sites.inner R).exists_turn (a := a) (((Matrix.of G).map A.ι).map ((Sites.inner R).turn γ₀)) room (Set.countable_iUnion cW) (Set.iUnion_subset lW)
    exact ⟨γ * γ₀, fun r l => (Sites.inner R).turn_turn .. ▸ moved r l, fun c m p => ⟨_, spans ⟨⟨c, m⟩, p⟩, .trans (congrArg _ (.trans (Matrix.ext fun _ _ => ((Sites.inner R).turn_turn ..).symm)
      (fixed ⟨⟨c, m⟩, p⟩ γ fun t k => fix t (Set.mem_iUnion_of_mem _ k)))) (img ⟨⟨c, m⟩, p⟩)⟩⟩
  obtain ⟨y, spans, img⟩ := odd a (by simp) row
  obtain ⟨⟨V₁, c₁, o₁⟩, ⟨V₂, c₂, o₂⟩, V₃, c₃, o₃⟩ := And.intro ((Sites.inner R).exists_off ((Matrix.of G).map A.ι))
    (And.intro ((Sites.inner R).exists_off (.of (e · · |>.1))) ((Sites.inner R).exists_off (replicateCol Unit (A.ι ∘ x))))
  obtain ⟨Z, shuts, low, rows, U₀, c₄, gives⟩ := exists_gives C ring pencils holds.clears full ample fit start whole Θ pole eff g eq (G := ((Matrix.of G).map A.ι).map ((Sites.inner R).turn γ))
    (c₁.union (c₂.union c₃)) fun U le => ⟨moved, fun r => o₃ _ (fun _ => mt (le <| .inr <| .inr ·)) r (), γ, _, e, _, units, rfl, fold, 
      o₁ _ fun _ => mt (le <| .inl ·),
      fun i l => ⟨((off i l).1.inter (o₂ Uᶜ (fun _ => mt (le <| .inr <| .inl ·)) i l)).mono fun _ => not_or.2, (off i l).2⟩⟩
  have back {ε} {c : Deg H} (p : IsConvex c.1) {X Y : Submodule _ (M.obj c)} {X' Y'} (x : X.map (C.ι p) ≤ X') (y : Y' ≤ Rk.closure (Y.map (C.ι p))) (l : xs X' Y' ≤ ε) : Rk X Y ≤ .ofReal ε := by
    grw [← Submodule.comap_map_eq_of_injective (C.inj p) Y, ← Rk.map_left, Rk.triangle _ (Rk.closure (Y.map (C.ι p))), Rk.closure_self, add_zero, Rk.mono x y, ← l]
    exact (ENNReal.ofReal_toReal (Prime.Yoneda.Rk_finite _ _)).ge
  have const (c) : N.Φ (𝐞 c) ∈ (Φ.comp j).range := (holds.bounds.const c).imp fun _ e => (congrArg Φ e).trans (comp _)
  have bounded (stable : ∀ (γ : 𝔖) z, γ • Φ (j z) ∈ (Φ.comp j).range) : C.IsOver (Φ.comp j) Z := by
    refine low _ (fun r l => ?_) fun m r l => ?_
    · obtain ⟨w, e⟩ : charted R Φ row (z.map j) r l ∈ (Φ.comp j).range := by
        rw [charted, Matrix.mul_apply]; exact Subring.sum_mem _ fun _ _ => Subring.mul_mem _ (const _) ⟨_, rfl⟩
      rw [val, Matrix.map_apply, ← e]; exact stable _ w
    rw [Sites.farMat_eq m]; simp only [Matrix.mul_apply]
    exact Subring.sum_mem _ fun c _ => Subring.mul_mem _ (Subring.sum_mem _ fun i _ => Subring.mul_mem _ (const _)
      ((holds.mem m ⟨(), i⟩ ⟨(), c⟩).imp fun _ e => (congrArg Φ e).trans (comp _))) (const _)
  have light (U) (count : Set.Countable U) (c) (m : c ∈ s) (p : IsConvex c.1) : Rk (Z.row c) ⊥ ≤ .ofReal (mass (hullOf Γ R U row p (Mx.img (z.map j)))) := by
    obtain ⟨⟨w, -, ew⟩, E, hull⟩ := And.intro (exists_img (hullOf Γ R U row p (Mx.img (z.map j)))) ((Sites.inner R).exists_isHull (a := a) c ((Matrix.of G).map A.ι) N.splits)
    refine back (Y := ⊥) p (((rows p).2 (inside c m)).trans (hull.turn γ).img.symm).le (Y' := Mx.img ((charted R Φ p (0 : Matrix _ Unit _)).map ((Sites.inner R).turn γ)))
      (by rintro _ ⟨v, rfl⟩; exact Set.mem_of_eq_of_mem (show _ *ᵥ v = 0 by simp [charted]) (Submodule.zero_mem _)) ?_
    refine (relLength_img_map_opField ((Sites.inner R).turn γ) (E.map N.splits.ring.subtype) _).trans_le ?_
    refine (relLength_mono₂ (le_img (E := charted R Φ p w) fun D zero => img_le_perp.2 ((hull.2 D).2 ⟨U, count, fun t joins l => ?_⟩)) le_rfl).trans ((relLength_img_charted_le ..).trans ?_)
    · obtain ⟨v, eq⟩ := Mx.img_le_img.1 (((Mx.img_mul ..).trans_le (le_iSup_of_le (f := fun t : {t // Prime.Joins a c t ∧ Lies Uᶜ t} =>
        (Mx.img (z.map j)).map (Mx.lin (Sites.step Γ R row p t.1))) ⟨t, joins, l⟩ le_rfl)).trans ((Rk.le_closure _).trans ew.ge))
      rw [val, farMat_charted comp joins one, eq, show charted R Φ p (w * v) = charted R Φ p w * v.map Φ from
        (congrArg _ (Matrix.map_mul (L := w.submatrix (⟨(), ·⟩) id))).trans (Matrix.mul_assoc ..).symm, ← Matrix.vecMul_vecMul, zero, Matrix.zero_vecMul]
    rw [ew]; exact (relLength_triangle₂ _ (hullOf Γ R U row p (Mx.img (z.map j))) _).trans (by
      generalize hullOf Γ R U row p (Mx.img (z.map j)) = X
      exact (add_le_add (le_of_eq (by simp [xs, Rk.closure_self])) (relLength_mono₂ le_rfl bot_le)).trans_eq (zero_add _))
  rw [show ((z.map j).submatrix (fun r => (⟨(), r⟩ : Σ _ : Unit, Fin (k a))) id).submatrix (fun r : Σ _ : Unit, Fin (k a) => r.2) id = z.map j from Matrix.ext fun _ _ => rfl] at unfolds
  have spread (U) (le : U ⊇ U₀ ∪ (V₀ ∪ V)) (count : U.Countable) : Gives C loc g U Z (Fintype.card (β ⊕ Unit)) ∧ Spreads g U (Fintype.card (β ⊕ Unit)) Z sub s ε := by
    simp only [Set.union_subset_iff] at le
    refine ⟨gives U le.1 count, _, unfolds U le.2.1, fun c m p => ⟨?_, light U count c m p⟩⟩
    obtain ⟨N₁, near, l⟩ := trim ⟨c, m⟩ (Finset.mem_univ _)
    have inner : hullOf Γ R U row p (Mx.img (z.map j)) ≤ N₁ := iSup_le fun t => l t.1 t.2.1 (t.2.2.mono (Set.compl_subset_compl.2 le.2.2))
    exact (relLength_mono₂ inner le_rfl).trans near
  clear light unfolds gives
  refine ⟨Z, x, g, shuts, bounded, back row ((Rk.le_closure _).trans img.ge) (le_trans ?_ ((rows row).1.trans (Rk.le_closure _)))
    (Y' := Mx.img (((Matrix.of G).map A.ι).map ((Sites.inner R).turn γ))) ?_, fun c m => ?_, _, Fintype.card_pos, _, c₄.union (c₀.union few), spread⟩
  · refine Prime.Inner.img_le_farHull row ?_
    rw [← smul_one γ, (Sites.inner R).farMat_smul (.one row), ← Matrix.map_mul, val, farMat_charted comp (.one row) one]
    rw [charted, step_submatrix, Sites.move_one, NearSectionPair.sec_one, one]; rfl
  · exact (relLength_img_map_opField ..).trans_le (val ▸ (relLength_img_charted_le ..).trans (spans ▸ close.1))
  obtain ⟨N₁, near, le⟩ := trim ⟨c, m⟩ (Finset.mem_univ _)
  have p := conv ⟨c, m⟩
  obtain ⟨⟨y, e, img⟩, ⟨w, -, ew⟩, E, hull⟩ := And.intro (odd c (by simp [m]) p) (And.intro (exists_img N₁) ((Sites.inner R).exists_isHull (a := a) c ((Matrix.of G).map A.ι) N.splits))
  refine back p (((rows p).2 (inside c m)).trans (hull.turn γ).img.symm).le img.le ?_
  refine (relLength_img_map_opField ((Sites.inner R).turn γ) (E.map N.splits.ring.subtype) _).trans_le ?_
  refine (relLength_mono₂ (le_img (E := charted R Φ p w) fun D zero => img_le_perp.2 ((hull.2 D).2 ⟨V, few, fun t joins l => ?_⟩)) le_rfl).trans ((relLength_img_charted_le ..).trans ?_)
  · obtain ⟨v, eq⟩ := Mx.img_le_img.1 (((Mx.img_mul ..).trans_le (le t joins l)).trans ((Rk.le_closure _).trans ew.ge))
    rw [val, farMat_charted comp joins one, eq, show charted R Φ p (w * v) = charted R Φ p w * v.map Φ from
      (congrArg _ (Matrix.map_mul (L := w.submatrix (⟨(), ·⟩) id))).trans (Matrix.mul_assoc ..).symm, ← Matrix.vecMul_vecMul, zero, Matrix.zero_vecMul]
  rw [ew, e]; exact (relLength_triangle₂ _ N₁ _).trans (by simpa [xs, Rk.closure_self] using near)

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement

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
namespace Likeness
variable (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := e) (Q := Q) (Θ := Θ) (J₀ := J₀)) {C : Prime.Strong.Chart Θ N.splits.ring.subtype M}

set_option maxHeartbeats 1600000 in
theorem exists_spread [HasLengths M] {𝓢 : Subring (Up Γ.E)} {loc : 𝓢 →+* N.splits.ring} (ring : IsLocalRing (N := N) loc Φ) (pencils : Γ.HasPencils)
    (full : ∀ b : Deg H, IsConvex b.1 → T.Full L (b + o)) (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)) (fit : IsFit L T) (start : IsConvex o.1) (whole : C.IsFull)
    (θ : Prime.Strong.Pole Y.all H) (pole : θ.Inverts M) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • θ.g).1) (holds : Sites.Holds Γ R j)
    (tame : ∀ z, e z ∈ Set.range A.ι) (stable : ∀ (γ : 𝔖) z, γ • e z ∈ e.range) (room : ¬(Set.range J₀)ᶜ.Countable) {Z₀} {sub : Sites.Sub Γ R j} (odd : ∀ s, IsOdd (C.along ℓ.acts) Φ Z₀ sub s)
    {𝔹 : Axes (Y.all.deg H) d} (inside : IsInside 𝔹.h) {w : ℕ} {η : ℝ} (pos : 0 < η) (flaws : ∀ t ∈ Finset.Icc 1 w, Summit.Generic.koszul 𝔹 (Z₀.mod ⊥) (t • 𝔹.h) ≤ .ofReal η) :
    ∃ (Z : _) (x : _) (g : Sites.Germ Γ R (a := (d + 1) • 𝔹.h) x), Shuts θ Z ∧ (∀ 𝓣 ≥ e.range, C.IsTame N.splits.matrices 𝓣 Z) ∧ IsNearby 𝔹 w η Z₀ Z ∧
      ∃ n > 0, ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, U.Countable → Gives (C.along ℓ.acts) loc g U Z n ∧ Spreads g U n Z sub ((Finset.Icc (d + 2) (d + 1 + w)).image (· • 𝔹.h)) η := by
  obtain rfl : Φ.comp j = e := RingHom.ext ℓ.val
  obtain ⟨Z, x, g, shuts, low, first, later, gives⟩ := exists_spreading (C.along ℓ.acts) ring pencils full ample fit start (Prime.Strong.Chart.IsFull.along whole _) θ pole eff holds ℓ.comp tame room Z₀ sub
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

end Likeness
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement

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
namespace Likeness
variable (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := e) (Q := Q) (Θ := Θ) (J₀ := J₀)) {C : Prime.Strong.Chart Θ N.splits.ring.subtype M}

set_option maxHeartbeats 1600000 in
theorem exists_spreadTrails [HasLengths M] {𝓢 : Subring (Up Γ.E)} {loc : 𝓢 →+* N.splits.ring} (ring : IsLocalRing (N := N) loc Φ) (pencils : Γ.HasPencils)
    (full : ∀ b : Deg H, IsConvex b.1 → T.Full L (b + o)) (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)) (fit : IsFit L T) (start : IsConvex o.1) (whole : C.IsFull)
    {θ : Prime.Strong.Pole Y.all H} (inverts : θ.Inverts M) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • θ.g).1)
    (holds : Sites.Holds Γ R j) (tame : ∀ z, e z ∈ Set.range A.ι) (stable : ∀ (γ : 𝔖) z, γ • e z ∈ e.range) (f : Prime.Strong.Fresh Θ) {D : Site ↪ Site} (move : f.e = moveHom D)
    (rows : ∀ t ∈ B.rows, D t = t) (off : .range D ⊆ (N.site '' .range J₀)ᶜ) (base : Prime.Strong.Base Θ W e) {Z₀} (kept : (ℓ.coords base).Keeps J Z₀) {𝔹 : Axes (Y.all.deg H) d}
    (cen : ∀ i, ∃ z : Subring.center Y.Ring, Y.all.value (𝔹.x i) = z) (inside : IsInside 𝔹.h) {w : ℕ} {η : ℝ} (pos : 0 < η)
    (flaws : ∀ t ∈ Finset.Icc 1 w, Summit.Generic.koszul 𝔹 (Z₀.mod ⊥) (t • 𝔹.h) ≤ .ofReal η) : ∃ (Z : _) (x : _) (g : Sites.Germ Γ R (a := (d + 1) • 𝔹.h) x),
      (∀ 𝓣 ≥ e.range, Prime.Strong.Trails N.splits.matrices C 𝓣 𝔹 (d + 1) w (f.part N.splits.matrices C (base.up C Z₀)) Z (germCostConst d w * η)) ∧
      (∀ κ : Robustness.Ranks.Kind (Y.all.deg H), (∀ y ∈ κ.unit, θ.Divides y) → Z.IsSteady (Y.all.rich H) κ) ∧
      ∃ n > 0, ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, U.Countable → Gives (C.along ℓ.acts) loc g U Z n ∧
        Spreads g U n Z (kept.sub holds) ((Finset.Icc (d + 2) (d + 1 + w)).image (· • 𝔹.h)) η := by
  replace flaws (t) (m : t ∈ Finset.Icc 1 w) := (koszul_odd (N := N) base whole f Z₀ cen inside.isConvex (a := t • 𝔹.h) (by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 m).1
    rw [succ_nsmul, add_sub_cancel_right]; exact Prime.many inside.isConvex t)).trans_le (flaws t m)
  obtain ⟨Z, x, g, shuts, low, near, gives⟩ := ℓ.exists_spread ring pencils full ample fit start whole θ inverts eff holds tame stable (room_of (N := N) off)
    (ℓ.odd base holds kept whole f move rows off) inside pos flaws
  have first := f.isTame N.splits.matrices whole (𝓣 := e.range) (by rintro _ ⟨z, rfl⟩; rw [move]; exact (exists_move_eq D (e z)).elim fun γ k => Set.mem_of_eq_of_mem k (stable γ z))
    (base.isTame N.splits.matrices whole (X := Z₀))
  exact ⟨Z, x, g, fun 𝓣 le => ⟨⟨fun _ p => let ⟨E, k⟩ := first p; ⟨E.map (Subring.inclusion le), k⟩, low 𝓣 le⟩,
    fun t m => (flaws t m).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left pos.le (le_add_of_nonneg_right (by positivity)))), fun t m =>
      have ⟨a, b⟩ := Finset.mem_Ioc.1 m; have k := near.near t (Finset.mem_Icc.2 ⟨a, le_add_left b⟩)
      ⟨near.koszul t (Finset.mem_Icc.2 ⟨a, b⟩), le_add_self.trans k, le_self_add.trans k⟩⟩, fun _ unit => inverts.steady_lift unit Z shuts, gives⟩

end Likeness
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
