import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ExtensionToSubmodules
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts

noncomputable section
open RankTwoForms GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ : Type} [Finite ι] [Finite κ]
  {P Q : Class K} {F N : SubField K} {σ : PartialRankEmbedding P K'} {X : K.Sub ι} {M : K.Mod ι} {Y : K.Res.Sub ι} {g : Equiv.Perm Site}

namespace GaussianFoundations.Class

variable (P) in
def fibres : Class K.Res := ⨅ D : {D : Class K.Res // D.Closed ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → D (Data.red X)}, D.1

theorem closed_fibres (P : Class K) : P.fibres.Closed := closed_iInf fun D => D.2.1

@[simp] theorem fibres_red (x : P X) : P.fibres (Data.red X) := iInf_apply.2 fun D => D.2.2 x

theorem fibres_le {D : Class K.Res} (c : D.Closed) (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → D (Data.red X)) : P.fibres ≤ D :=
  iInf_le_of_le ⟨D, c, h⟩ le_rfl

theorem fibres_mono (l : P ≤ Q) : P.fibres ≤ Q.fibres := fibres_le Q.closed_fibres fun _ _ _ x => fibres_red (l x)

theorem fibres_perm (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → P (perm g X)) (y : P.fibres Y) : P.fibres (perm g Y) :=
  fibres_le (P.closed_fibres.preimage (perm g)) (fun _ _ _ x => by simpa using fibres_red (h x)) y

theorem HasTwists.exists_relImage (h : P.HasTwists) (t : ℚ) : ∃ Z : K.Sub (Unit ⊕ Unit), P Z ∧ (sub Z).relImage (ball 0) = ball t := by
  have k {Z : K.Sub (Unit ⊕ Unit)} (z : Z.comap .inr = ⊥) : (sub Z).relImage ((lat Z).map .fst) = (lat Z).map .snd := by
    ext y; simp only [mem_relImage, mem_map_fst, mem_map_snd]
    refine exists_congr fun x => ⟨fun ⟨⟨u, m⟩, r⟩ => ?_, fun m => ⟨⟨y, m⟩, lat_le_sub Z m⟩⟩
    have : y - u ∈ (sub Z).relImage ⊥ := mem_relImage.2 ⟨0, zero_mem _, by simpa using r.sub (lat_le_sub Z m)⟩
    rw [relImage_bot, ← Hom.map_comap, z] at this
    rwa [show y = u by simpa [sub_eq_zero] using this]
  have pos (t : ℚ) (p : 0 < t) : ∃ Z : K.Sub (Unit ⊕ Unit), P Z ∧ (sub Z).relImage (ball 0) = ball t ∧ (sub Z.relSymm).relImage (ball t) = ball 0 := by
    obtain ⟨Z, z, e⟩ := h t p
    have a : (Data.red Z).map .snd = ⊥ := by rw [← fib_lat_map, e, fib_ball (mod_cast p)]
    have b : Z.map .snd = ⊤ := by simpa using congrArg (ValuedField.span ·) e
    have r := rk_map_snd_add Z; have s := rk_map_snd_add (Data.red Z)
    have u : rk ((Data.red Z).comap .inl) ≤ rk ((Data.red Z).map .fst) := rk_mono fun x m => Lin.Sub.mem_map.2 ⟨_, Lin.Sub.mem_comap.1 m, by simp⟩
    have v := (rk_map_red_le_test .fst Z one_pos).trans (test_le_rk_map .fst Z one_pos)
    have w := rk_le_card (Z.map .fst)
    simp [a, b, Data.red.rk_eq] at r s w
    have f : (lat Z).map .fst = ball 0 := (map_le_ball _ (lat_le_ball Z)).antisymm <| fib_eq_top.1 <|
      eq_of_le_of_rk_le le_top (by simp; linarith [rk_nonneg (Z.comap .inl)])
    refine ⟨Z, z, f ▸ e ▸ k (rk_eq_zero.1 (by linarith [rk_map_fst_add Z, rk_nonneg (Z.comap .inr)])), ?_⟩
    have c : lat Z.relSymm = (lat Z).relSymm := rel_ext fun _ _ => by rw [lat, lat, ← ball_prod]; simp [-ball_prod, and_comm]
    have m (A : K.Mod (Unit ⊕ Unit)) : A.relSymm.map .fst = A.map .snd ∧ A.relSymm.map .snd = A.map .fst := by
      constructor <;> ext <;> rw [mem_map_fst, mem_map_snd] <;> simp
    simpa [c, m, e, f] using k (Z := Z.relSymm) (.trans (by rw [← relImage_bot, ← relPreimage_bot, relImage_relSymm])
      (rk_eq_zero.1 (show rk (Z.comap .inl) = 0 by linarith [rk_nonneg (Z.comap .inl)])))
  obtain n | rfl | p := lt_trichotomy t 0
  · obtain ⟨Z, z, -, e⟩ := pos (-t) (by simpa); exact ⟨_, P.relSymm z, by simpa using congrArg (twist (t : ℝ) ·) e⟩
  · exact ⟨Lin.Sub.relOfMat 1, by simp⟩
  · exact (pos t p).imp fun _ h => ⟨h.1, h.2.1⟩

theorem HasTwists.fibres_fib (h : P.HasTwists) (m : P.mods M) : P.fibres (fib M) := P.closed_fibres.of_dist fun ε p => by
  obtain ⟨δ, d, q⟩ := (((tendsto_lead_zero M).eventually_lt_const (lt_add_of_pos_right _ p)).and self_mem_nhdsWithin).exists
  obtain ⟨κ, _, t, R, r, rfl, -⟩ := m
  choose u a b using fun i => exists_rat_btwn (sub_lt_self (t i) q)
  choose Z z e using fun i => h.exists_relImage (u i)
  let D : K.Sub (κ ⊕ κ) := Lin.Sub.inter fun i => (Z i).comap (.pull (Sum.map (fun _ => i) fun _ => i))
  have k : (sub D).relImage (ball 0) = polyball (u ·) := by
    have r (x y) : (sub D).Rel x y ↔ ∀ i, (sub (Z i)).Rel (fun _ => x i) fun _ => y i := by
      simp only [D, Lin.Sub.Rel, Hom.map_inter, Hom.map_comap, mem_inter, Lin.Sub.mem_comap]; congr! 2; ext (_ | _) <;> simp
    ext; simp only [mem_polyball, ← e, mem_relImage, r, mem_ball_iff (ι := κ), ← forall_and, (Equiv.funUnique Unit _).symm.surjective.exists, Classical.skolem]; rfl
  have l : fib (ballImage t R) ≤ fib (ballImage (u ·) R) := fib.mono (by unfold ballImage; gcongr; exact polyball_anti fun i => (b i).le)
  have l' : fib (ballImage (u ·) R) ≤ lead δ (ballImage t R) := fib.mono (by simp [ballImage]; gcongr; exact polyball_anti fun i => by linarith [a i])
  refine ⟨fib (ballImage (u ·) R), ?_, by rw [dist_of_le l]; linarith [rk_mono l']⟩
  have s (R : K.Sub (κ ⊕ ι)) : (sub R).relImage (ball 0) ⊓ ball 0 = (lat R).map .snd := by
    ext; rw [mem_map_snd, lat, ← ball_prod]; simp only [rel_inf, rel_prod, mem_inf, mem_relImage]; tauto
  rw [show ballImage (u ·) R = (sub (R.relComp D)).relImage (ball 0) by simp [ballImage, ← k], ← fib_inf_ball, s, fib_lat_map]
  exact Class.map _ (fibres_red (P.relComp r (P.inter fun i => P.comap (z i))))

theorem HasTwists.fibres_lead (h : P.HasTwists) (t : ℝ) (m : P.mods M) : P.fibres (lead t M) := h.fibres_fib (submoduleClass_twist _ m)

end GaussianFoundations.Class

namespace GaussianFoundations.Galois.SubField

variable (F) in
def fibres : SubField K.Res := ⟨F.toClass.fibres, F.closed_fibres, fun g => Class.fibres_perm fun _ _ _ => F.perm_mem g⟩

@[simp] theorem fibres_red (x : F X) : F.fibres (Data.red X) := Class.fibres_red x

theorem fibres_le {E : SubField K.Res} : F.fibres ≤ E ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, F X → E (Data.red X) :=
  ⟨fun l _ _ _ x => l (fibres_red x), fun h => Class.fibres_le E.closed h⟩

@[gcongr] theorem fibres_mono (l : F ≤ N) : F.fibres ≤ N.fibres := fibres_le.2 fun _ _ _ x => fibres_red (l x)

end GaussianFoundations.Galois.SubField

theorem RankTwoForms.IsPart.exists_fibres (h : IsPart F) : ∃ (I : Type) (_ : Countable I) (n : I → ℕ) (A : ∀ i, K.Sub (Fin (n i))),
    (∀ i, F (A i) ∧ finitary (A i)) ∧ F.fibres = .gen fun i => Data.red (A i) := by
  obtain ⟨D, c, l, f, d⟩ := h.exists_dense
  refine ⟨D.Members, c.members, _, (·.2.1), fun X => ⟨l X.2.2, f X.2.2⟩, le_antisymm (SubField.fibres_le.2 fun ι _ X x => ?_)
    (SubField.gen_le.2 fun X => F.fibres_red (l X.2.2))⟩
  refine (Class.reindex_iff _ (e := Finite.equivFin ι)).1 ((SubField.closed _).of_dist fun ε p => ?_)
  obtain ⟨g, Y, y, e⟩ := d (F.reindex (e := Finite.equivFin ι) x) ε p
  exact ⟨_, SubField.perm_mem _ g (SubField.gen_self (fun X : D.Members => Data.red X.2.1) ⟨_, Y, y⟩), by simpa using (Data.red.dist_le _ _).trans_lt e⟩

theorem RankTwoForms.IsPart.fibres (h : IsPart F) : IsPart F.fibres :=
  have ⟨_, _, _, _, a, e⟩ := h.exists_fibres; e ▸ .gen fun i => (a i).2.imp fun _ => .imp_right Data.red.on

namespace GaussianFoundations.PartialRankEmbedding

theorem ext_fibres {L : Lin} [Ranked L] (φ ψ : PartialRankEmbedding P.fibres L) (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → φ (Data.red X) = ψ (Data.red X))
    (y : P.fibres Y) : φ Y = ψ Y :=
  (Class.fibres_le (D := φ.equalizer ψ.toPHom) (fun ι _ => by simpa using (P.closed_fibres ι).isClosed_eq φ.continuousOn ψ.continuousOn)
    (fun _ _ _ x => (φ.equalizer_apply _).2 ⟨by simp [x], h x⟩) y).2

namespace IsValued
variable (h : σ.IsValued)

include h in
theorem exists_res : ∃ τ : PartialRankEmbedding P.fibres K'.Res, ∀ {ι : Type} [Finite ι] {M : K.Mod ι}, P.mods M → fib (h.mod M) = τ (fib M) := by
  let b : Pairing K.Res K'.Res := ⟨fun Y Y' => ∃ M, P.mods M ∧ fib M = Y ∧ fib (h.mod M) = Y', ⟨⊤, by simp⟩,
    fun ⟨M, m, e⟩ ⟨N, n, e'⟩ => ⟨_, P.mods.prod m n, by simp [m, n, e, e']⟩⟩
  let m := b.matching fun _ _ _ _ f _ _ => by
    rintro ⟨M, m, rfl, rfl⟩
    rw [← fib_inf_ball, ← fib_inf_ball M, ← fib_map f inf_le_right, ← fib_map f inf_le_right]
    refine tendsto_nhds_unique ((tendsto_len_div (map_le_ball f inf_le_right)).congr fun t => ?_) (tendsto_len_div (map_le_ball f inf_le_right))
    rw [(((h.sameBallImagePresentation_mod m).inf (.ball 0)).map f).len_eq (.ball t) h (by within)]
  obtain ⟨φ, e⟩ := m.exists_pEmb le_rfl
  have r {ι : Type} [Finite ι] {M : K.Mod ι} (x : P.mods M) : m.Rel (fib M) (fib (h.mod M)) := Pairing.Expr.of ⟨M, x, rfl, rfl⟩
  exact ⟨φ.closure.restrict (Class.fibres_le m.dom.closed_closure fun _ _ X x => m.dom.le_closure (fib_sub X ▸ ⟨_, r (Class.submoduleClass_sub x)⟩)),
    fun x => ((φ.closure_apply ⟨_, r x⟩).trans (e (r x))).symm⟩

def res : PartialRankEmbedding P.fibres K'.Res := h.exists_res.choose

theorem fib_mod (m : P.mods M) : fib (h.mod M) = h.res (fib M) := h.exists_res.choose_spec m

theorem lead_mod (t : ℝ) (m : P.mods M) : lead t (h.mod M) = h.res (lead t M) := by rw [lead, ← h.mod_twist _ m, h.fib_mod (Class.submoduleClass_twist _ m), lead]

@[simp] theorem res_red (x : P X) : h.res (Data.red X) = Data.red (σ X) := by rw [← fib_sub, ← h.fib_mod (Class.submoduleClass_sub x), h.mod_sub x, fib_sub]

theorem res_mem {P' : Class K'} (l : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → P' (σ X)) (y : P.fibres Y) : P'.fibres (h.res Y) :=
  (Class.fibres_le (h.res.closed_preimage P.closed_fibres P'.closed_fibres) (fun _ _ _ x => by simp [x, l x]) y).2

theorem range_res : h.res.range = σ.range.fibres := le_antisymm (by rintro _ _ _ ⟨_, y, rfl⟩; exact h.res_mem (fun _ _ _ => σ.range_self) y)
  (Class.fibres_le (h.res.closed_range P.closed_fibres) fun _ _ _ ⟨_, x, e⟩ => ⟨_, Class.fibres_red x, e ▸ h.res_red x⟩)

theorem res_congr {τ : PartialRankEmbedding Q K'} (k : τ.IsValued) (e : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → Q X ∧ τ X = σ X) : P.fibres Y → k.res Y = h.res Y :=
  ext_fibres (k.res.restrict (Class.fibres_mono fun _ _ _ x => (e x).1)) h.res fun _ _ _ x => by simp [x, e x]

theorem comp_res {K'' : Lin} [Tensor K''] [ValuedField K''] {P' : Class K'} {τ : PartialRankEmbedding P' K''} (k : τ.IsValued) (l) :
    P.fibres Y → (h.comp k l).res Y = k.res (h.res Y) := ext_fibres _ (k.res.comp h.res fun _ _ _ => h.res_mem l) fun _ _ _ x => by simp [x, l x]

theorem symm_res : P.fibres Y → h.symm.res (h.res Y) = Y :=
  ext_fibres (h.symm.res.comp h.res fun _ _ _ => h.res_mem fun _ _ _ => σ.range_self) (.id _) fun _ _ _ x => by simp [x]

theorem res_perm (e : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → P (perm g X) ∧ σ (perm g X) = perm g (σ X)) :
    P.fibres Y → h.res (perm g Y) = perm g (h.res Y) :=
  ext_fibres (h.res.comp ((perm g).toPartialRankEmbedding _) fun _ _ _ => Class.fibres_perm fun _ _ _ x => (e x).1) ((perm g).compPEmb h.res) fun _ _ _ x => by
    change h.res (perm g _) = _; simpa [x, e x] using h.res_red (e x).1

def resField {σ : PartialFieldEmb F K'} (h : σ.IsValued) : PartialFieldEmb F.fibres K'.Res := ⟨h.res, fun g _ => h.res_perm fun _ _ _ x => ⟨F.perm_mem g x, σ.map_perm g x⟩⟩

@[simp] theorem resField_apply {σ : PartialFieldEmb F K'} (h : σ.IsValued) : h.resField Y = h.res Y := rfl

end IsValued
end GaussianFoundations.PartialRankEmbedding
