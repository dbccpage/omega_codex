import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.LatticeBasis
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.DirectSumInvariance
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField FinModule

variable {K : Lin} [Tensor K] [ValuedField K] {α ι κ : Type} [Finite ι] [Finite κ] {S T : Set Site} {d e ε θ v : ℝ} {y y' : FinModule K α Unit}

theorem lenLe_pow {Y Z : K.Mod Unit} (h : LenLe e Y Z) (ι : Type) [Finite ι] : LenLe (Nat.card ι * e) (Y.pow ι) (Z.pow ι) :=
  ⟨by gcongr; exact h.within, by rw [len_pow _ _ h.within]; gcongr; exact h.le⟩

theorem exists_rk_off {r : ℝ} (c : S.Countable) (p : 0 ≤ r) (l : r ≤ Nat.card ι) : ∃ G : K.Sub ι, On Sᶜ G ∧ rk G = r := by
  obtain ⟨G, -, -, -, e⟩ := (rich_top (Ω := K)).exists_between (N' := (⊥ : K.Sub ι)) (N := ⊤) (t := r) trivial trivial le_top (by simpa) (by simpa)
  obtain ⟨g, -, o⟩ := exists_perm_off (X := (⊤ : K.Sub ι)) c (Class.top _) G
  exact ⟨_, o, by simpa⟩

@[simps] def along (y : FinModule K α Unit) (G : K.Sub ι) : FinModule K α ι := ⟨y.lattice.pow ι ⊓ sub G, fun i => (y.rel i).pow ι, rk G * y.unit⟩

theorem mem_pow_of_rel {R : K.Sub (ι ⊕ κ)} {G G'} {Y : K.Mod Unit} (i : GraphIso R ⊥ G ⊥ G') (j : (red R).map .fst = red G)
    (a : Apart Y (sub R)) {x x'} (r : (sub R).Rel x x') (m : x ∈ Y.pow ι) : x' ∈ Y.pow κ := by
  have e := congrArg (Y • ·) (lat_map (A := R) (f := .fst) (by rw [i.source, j]))
  rw [smul_map _, smul_lat, smul_lat, Hom.map_map] at e
  obtain ⟨z, r', m'⟩ := mem_map_fst.1 (e.le ⟨mem_map_fst.2 ⟨_, r⟩, m⟩)
  have : x' - z ∈ sub (⊥ : K.Sub κ) := (i.hom sub).mem_slack.2 (by simpa using r.sub (R := sub R) r')
  obtain rfl : x' = z := by simpa [sub_eq_zero] using this
  exact mem_pow.2 fun k => mem_pow.1 m' (.inr k)

theorem matches_along {G : K.Sub ι} {G' : K.Sub κ} (c : S.Countable) (a : y.Lies S) (l : T ⊆ S) (t : ValuedField.Lies Tᶜ y.lattice)
    (o : On Sᶜ G) (o' : On Sᶜ G') (r : rk G = rk G') :
    ∃ Γ, ValuedField.Lies Tᶜ Γ ∧ Matches 0 (along y G) (along y G') Γ := by
  obtain ⟨R, off, i, j⟩ : ∃ R, On Sᶜ R ∧ GraphIso R ⊥ G ⊥ G' ∧ GraphIso (red R) ⊥ (red G) ⊥ (red G') := by
    obtain ⟨R, i, j, -⟩ := exists_integral_iso r
    obtain ⟨g, e, off⟩ := exists_perm_off c (Class.prod _ o o') R
    obtain ⟨e, e'⟩ : perm g G = G ∧ perm g G' = G' := ⟨by simpa using congrArg (map .fst) e, by simpa using congrArg (map .snd) e⟩
    exact ⟨_, off, by simpa [e, e'] using i.hom (perm g).toHom, by rw [← e, ← e']; simpa using j.hom (perm g).toHom⟩
  have iff {Y : K.Mod Unit} (l : ValuedField.Lies S Y) {x x'} (r : (sub R).Rel x x') : x ∈ Y.pow ι ↔ x' ∈ Y.pow κ :=
    ⟨mem_pow_of_rel i j.source (by sites) r, mem_pow_of_rel i.symm (red.map_relSymm R ▸ j.symm.source)
      (Lies.apart l (lies_sub.2 (Class.relSymm _ off)) disjoint_compl_right) (by simpa using r)⟩
  have k := i.hom sub; have := a.lattice
  exact ⟨_, by simp only [along_lattice]; sites, matches_of_iff _ (sub R) (inf_le_right.trans k.source.ge) (inf_le_right.trans k.target.ge) fun x x' r =>
    ⟨and_congr (iff a.lattice r) (iff_of_true (k.mem_source.2 ⟨_, r⟩) (k.mem_target.2 ⟨_, r⟩)), fun n => iff (a.rel n) r⟩⟩

theorem matches_pow {Z Z' Γ} (h : Matches e (y.times Z) (y'.times Z') Γ) (o : ValuedField.Lies S Γ) (ι : Type) [Finite ι] :
    ∃ Δ, ValuedField.Lies S Δ ∧ Matches (Nat.card ι * e) (along y (Z.pow ι)) (along y' (Z'.pow ι)) Δ := by
  obtain ⟨Δ, l, rel⟩ : ∃ Δ : K.Mod (ι ⊕ ι), ValuedField.Lies S Δ ∧ ∀ x x', Δ.Rel x x' ↔ ∀ j, Γ.Rel (fun _ => x j) fun _ => x' j :=
    ⟨inter fun j : ι => Γ.comap (.prod (.pull fun _ => j) (.pull fun _ => j)), Class.inter _ fun _ => Class.comap _ o, fun x x' => by simp [Lin.Sub.Rel, Function.comp_def]⟩
  have image (A : K.Mod Unit) : Δ.relImage (A.pow ι) = (Γ.relImage A).pow ι := by
    ext x; simp only [mem_relImage, mem_pow, rel, ← forall_and]
    exact ⟨fun ⟨_, h⟩ j => ⟨_, h j⟩, fun h => by choose z h using h; exact ⟨(z · ()), h⟩⟩
  have preimage (A : K.Mod Unit) : Δ.relPreimage (A.pow ι) = (Γ.relPreimage A).pow ι := by
    ext x; simp only [mem_relPreimage, mem_pow, rel, ← forall_and]
    exact ⟨fun ⟨_, h⟩ j => ⟨_, h j⟩, fun h => by choose z h using h; exact ⟨(z · ()), h⟩⟩
  have eq (y : FinModule K α Unit) (Z : K.Sub Unit) : (along y (Z.pow ι)).lattice = (y.times Z).lattice.pow ι := by ext; simp [forall_and]
  refine ⟨Δ, l, ?_, ?_, ?_, fun i => by simpa [image] using lenLe_pow (h.image i) ι, fun i => by simpa [preimage] using lenLe_pow (h.preimage i) ι⟩
  · intro x m
    have := fun j => mem_prod.1 (h.le ((rel (x ∘ .inl) (x ∘ .inr)).1 (by simpa [Lin.Sub.Rel]) j))
    rw [eq, eq]; exact mem_prod.2 ⟨mem_pow.2 fun j => (this j).1, mem_pow.2 fun j => (this j).2⟩
  · rw [eq, (by simpa [relPreimage] using preimage ⊤ : Δ.map .fst = (Γ.map .fst).pow ι)]; exact lenLe_pow h.fst ι
  · rw [eq, (by simpa [relImage] using image ⊤ : Δ.map .snd = (Γ.map .snd).pow ι)]; exact lenLe_pow h.snd ι

theorem exists_matches [Countable α] (h : Alike T ε y y') (cT : T.Countable) (t : ValuedField.Lies Tᶜ y.lattice) (t' : ValuedField.Lies Tᶜ y'.lattice)
    (n : y.unit ≤ Nat.card ι * y'.unit) :
    ∃ (G : K.Sub ι) (Γ : _), ValuedField.Lies Tᶜ Γ ∧ Matches (ε * y.unit) y (along y' G) Γ := by
  obtain ⟨S, cS, sub, a, b⟩ : ∃ S : Set Site, S.Countable ∧ T ⊆ S ∧ y.Lies S ∧ y'.Lies S := by
    obtain ⟨⟨S, c, a⟩, S', c', b⟩ := And.intro y.exists_lies y'.exists_lies
    exact ⟨T ∪ (S ∪ S'), cT.union (c.union c'), by simp, a.mono (by grind), b.mono (by grind)⟩
  obtain ⟨m, Z, Z', Γ, one, z, z', o, eq, h⟩ : ∃ (m : ℕ) (Z Z' Γ : _), m * rk Z = 1 ∧ On Sᶜ Z ∧ On Sᶜ Z' ∧ ValuedField.Lies Tᶜ Γ ∧
      rk Z * y.unit = rk Z' * y'.unit ∧ Matches (ε * (rk Z * y.unit)) (y.times Z) (y'.times Z') Γ := by
    obtain ⟨Z, Z', Γ, z, z', o, -, p, eq, h⟩ := h.fresh cT cS a b
    have p : 0 < rk Z := (rk_nonneg Z).lt_of_ne' (left_ne_zero_of_mul p.ne')
    obtain ⟨U, cU, u, _, _⟩ := Site.exists_large ((eventually_lies Γ).and ((eventually_on Z).and (eventually_on Z')))
    obtain ⟨m, hm⟩ := exists_nat_ge (1 / rk Z)
    rw [div_le_iff₀ p] at hm
    obtain ⟨W, w, r⟩ := exists_rk_off (K := K) (ι := Unit) (cS.union cU) (r := (m * rk Z)⁻¹) (by positivity) (by simpa using inv_le_one_of_one_le₀ hm)
    have k := h.times (S := S ∪ U) ((a.mono Set.subset_union_left).times (by sites)) ((b.mono Set.subset_union_left).times (by sites)) (Lies.inr u) w
    have i : Indep Z W := by sites
    have i' : Indep Z' W := by sites
    rw [times_times i, times_times i'] at k
    refine ⟨m, Z ⊓ W, Z' ⊓ W, _, ?_, by sites, by sites, by sites, ?_, k.mono (le_of_eq ?_)⟩ <;> simp only [i.rk_inf, i'.rk_inf]
    exacts [by rw [← mul_assoc, r, mul_inv_cancel₀ (by positivity)], by linear_combination rk W * eq, by ring]
  obtain ⟨-, Z₀, Z₀', -, -, -, -, -, -, -, p, e, -⟩ := ‹Alike T ε y y'›
  have p : 0 < y'.unit := pos_of_mul_pos_right (e ▸ p) (rk_nonneg _)
  obtain ⟨G, g, r⟩ := exists_rk_off (K := K) (ι := ι) cS (rk_nonneg (Z'.pow (Fin m))) (le_of_mul_le_mul_right (by simpa [mul_assoc, ← eq, ← mul_assoc _ (rk Z), one]) p)
  obtain ⟨Γ₁, o₁, h₁⟩ := matches_along (G := (⊤ : K.Sub Unit)) (G' := Z.pow (Fin m)) cS a sub t (by sites) (by sites) (by simp [one])
  obtain ⟨Γ₂, o₂, h₂⟩ := matches_pow h o (Fin m)
  obtain ⟨Γ₃, o₃, h₃⟩ := matches_along cS b sub t' (by sites) g r.symm
  rw [show along y ⊤ = y by simp [along]] at h₁
  exact ⟨G, _, Class.relComp _ o₃ (Class.relComp _ o₂ o₁), ((h₁.trans h₂).trans h₃).mono (le_of_eq (by simp only [Nat.card_fin]; linear_combination ε * y.unit * one))⟩

theorem exists_section (Γ : K.Mod (Unit ⊕ ι)) (cT : T.Countable) (o : ValuedField.Lies Tᶜ Γ) (p : 0 < d) (h : LenLe (d * ε) (ball 0) (Γ.map .fst)) :
    ∃ s : K.Map Unit ι, On Tᶜ s.graph ∧ s.act (ball 0) ≤ Γ.map .snd ∧ (∀ B, Nearly 0 ε (ball 0 ⊓ B) (ball 0 ⊓ s.submodulePreimage (Γ.relImage B))) ∧
      ∀ Z, Nearly d ε (ball 0 ⊓ s.submodulePreimage Z) (Γ.relPreimage Z) := by
  obtain ⟨s, os, graph⟩ : ∃ s : K.Map Unit ι, On Tᶜ s.graph ∧ Γ.map .fst ≤ (sub s.graph ⊓ Γ).map .fst := by
    obtain ⟨e, range, fix, act⟩ := exists_proj_act Γ (Lin.Sub.ker .fst)
    let s : K.Map Unit ι := -(Lin.Map.ofMat .snd).comp (e.comp (.ofMat .inl))
    have eq : (Lin.Map.pair 1 s).comp (.ofMat .fst) = 1 - e := by
      refine DFunLike.ext _ _ fun x => ?_
      have : e x = e (Sum.elim (x ∘ .inl) 0) + Sum.elim (0 : Unit → K.M) (x ∘ .inr) := by
        rw [← fix (Sum.elim 0 _) (by simp), ← map_add]; congr 1; ext (i | i) <;> simp
      have z := range (Sum.elim (x ∘ .inl) 0)
      ext (i | i) <;> simp_all [s, funext_iff, Function.comp_def]
    have le : Γ.map .fst ≤ (sub s.graph ⊓ Γ).map .fst := by
      rintro _ ⟨x, m, rfl⟩
      refine mem_map_fst.2 ⟨sub.onMap s (Mat.fst.app x), by rw [Hom.map_graph]; exact Lin.Map.rel_graph.2 rfl, ?_⟩
      have := congrArg (sub.onMap · x) eq
      simp at this
      simpa [this] using sub_mem m (act.le ((mem_act _).2 ⟨x, m, rfl⟩)).1
    obtain ⟨U, u, c, l⟩ := ValuedField.Lies.exists_countable o
    obtain ⟨g, _, f, -, -, _, _⟩ := exists_perm_fresh c cT s.graph
    exact ⟨(perm g).onMap s, by rw [← Hom.map_graph]; sites, by simpa [← Hom.map_graph, ValuedField.Lies.fixed l f] using (move g).mono le⟩
  obtain ⟨π, oπ, into, big⟩ : ∃ π : K.Map Unit Unit, On Tᶜ π.graph ∧ twist d (π.act (ball 0)) ≤ Γ.map .fst ∧ 1 - ε ≤ rk (π.graph.comap (.pair (1 : Mat Unit Unit) 1)) := by
    obtain ⟨A, le, r⟩ := exists_lat_le (twist (-d) (Γ.map .fst))
    obtain ⟨π, -, fix, act⟩ := exists_proj_act (ball 0) A
    have big : 1 - ε ≤ rk (π.graph.comap (.pair (1 : Mat Unit Unit) 1)) := by
      have := (excess_lead_le_gens d (twist d (ball 0)) _).trans (Nearly.of_len p h.le h.within).gens_le
      rw [lead.eq_1 d (Γ.map _), ← r] at this
      simp [excess_of_ge₂] at this
      linarith [rk_mono (show A ≤ π.graph.comap (.pair (1 : Mat Unit Unit) 1) from fun x m => by simpa [mem_iff_rel] using fix x m)]
    obtain ⟨U, u, c, l⟩ := ValuedField.Lies.exists_countable o
    obtain ⟨g, _, f, -, -, _, _⟩ := exists_perm_fresh c cT π.graph
    refine ⟨(perm g).onMap π, by rw [← Hom.map_graph]; sites, ?_, by rwa [← Hom.map_graph, ← Hom.map_comap, (perm g).rk_eq]⟩
    simpa [move_act, ValuedField.Lies.fixed l f] using (move g).mono (twist_le_iff.2 ((act.trans (inf_comm ..)).le.trans le))
  have most : Nearly 0 ε (ball 0) (ball 0 ⊓ sub (π.graph.comap (.pair (1 : Mat Unit Unit) 1))) := by
    simpa only [Lax.map_top, inf_top_eq] using ((Nearly.nearly_zero_excess ⊤ (π.graph.comap (.pair (1 : Mat Unit Unit) 1))).mono le_rfl (e' := ε) (by simp [excess_of_ge₂]; linarith)).inf_left (ball 0)
  have rel {x} (m : x ∈ ball 0 ⊓ sub (π.graph.comap (.pair (1 : Mat Unit Unit) 1))) : Γ.Rel (fun i => scalar d (x i)) (sub.onMap (s.comp ((scalarMap d).comp π)) x) := by
    have fix : sub.onMap π x = x := by simpa [Hom.map_graph, mem_iff_rel] using m.2
    obtain ⟨z, a, b⟩ := mem_map_fst.1 (graph (into (mem_twist.2 ((mem_act _).2 ⟨x, m.1, fix⟩))))
    rw [Hom.map_graph] at a
    have e : sub.onMap (scalarMap d) x = fun i => scalar d (x i) := by rw [← Lin.Map.rel_graph, ← Hom.map_graph, graph_scalarMap, rel_scalarRel]
    simpa [fix, e, Lin.Map.rel_graph.1 a] using! b
  refine ⟨s.comp ((scalarMap d).comp π), Class.HasMap.comp os (Class.HasMap.comp (by simp [Class.HasMap]) oπ), ?_,
    fun B => (most.inf_right B).trans_le fun x m => ⟨m.1.1, (mem_preact _).2 (mem_relImage.2 ⟨_, twist_le B p.le (mem_twist.2 m.2), rel m.1⟩)⟩,
    fun Z => ((most.inf_right _).trans (.of_twist p.le fun z m => ?_)).mono⟩
  · rw [act_comp, act_comp, act_scalarMap, act_le_iff]
    intro x m
    obtain ⟨z, a, b⟩ := mem_map_fst.1 (graph (into m))
    rw [Hom.map_graph] at a
    exact (mem_preact _).2 (Lin.Map.rel_graph.1 a ▸ mem_map_snd.2 ⟨x, b⟩)
  · obtain ⟨x, rfl⟩ : ∃ x : Unit → _, (fun i => scalar d (x i)) = z := ⟨fun i => (scalar d).symm (z i), by simp⟩
    replace m := mem_twist.1 m
    exact mem_relPreimage.2 ⟨_, (mem_preact _).1 m.2, rel m.1⟩

theorem exists_basis [Countable α] {Ψ : α → K.Sub (Unit ⊕ Unit)} (h : Alike T (ε ^ 2 * θ * v) y (presented θ v Ψ)) (cT : T.Countable)
    (t : ValuedField.Lies Tᶜ y.lattice) (n : v⁻¹ ≤ Nat.card ι * y.unit) (pv : 0 < v) (p : 0 < θ) (e : ε ∈ Set.Ioc 0 1) : ∃ s : K.Map Unit ι, On Tᶜ s.graph ∧ s.act (ball 0) ≤ y.lattice.pow ι ∧
      ∀ i, letI Q := ball 0 ⊓ s.submodulePreimage ((y.rel i).pow ι); letI R := (presented θ v Ψ).rel i
        LenLe (3 * ε * θ) Q R ∧ LenLe (3 * ε * θ) (ball 0 ⊓ R) (Q ⊔ ball θ) := by
  obtain ⟨G, Γ, o, m⟩ := exists_matches h.symm cT (lies_ball ..) t n
  replace m := m.mono (le_of_eq (by simp [field] : _ = ε * θ * ε))
  have d := mul_pos e.1 p
  have small := mul_le_of_le_one_right d.le e.2
  obtain ⟨s, off, le, image, preimage⟩ := exists_section Γ cT o d m.fst
  refine ⟨s, off, le.trans (by simpa [relImage] using (m.relImage_le ⊤).trans inf_le_left), fun i => ⟨?_, ?_⟩⟩
  · exact (((preimage ((y.rel i).pow ι)).trans_le le_sup_left).lenLe_ball inf_le_left le_sup_right p.le |>.trans ((m.preimage i).sup (.of_le le_sup_right))).mono
  · have : LenLe (ε * θ * ε) (s.submodulePreimage (Γ.relImage ((presented θ v Ψ).rel i))) (s.submodulePreimage ((y.rel i).pow ι)) := by
      simpa only [preact_eq_relPreimage, along_rel] using (m.image i).relPreimage (sub s.graph)
    exact (((image _).trans_le le_sup_left).lenLe_ball inf_le_left le_sup_right p.le |>.trans ((this.inf_left _).sup_right _)).mono

end RankTwoForms.Heights.Complete
