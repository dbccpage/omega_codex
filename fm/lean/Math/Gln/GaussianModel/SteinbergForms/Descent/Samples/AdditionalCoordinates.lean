import Gln.GaussianModel.SteinbergForms.Descent.Samples.SimpleModuleCube
import Gln.GaussianModel.SteinbergForms.Descent.Samples.ConditionFamily

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Real Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {I E : Type} [DecidableEq I] [DecidableEq E] {h n s : ℕ} {γ : ℝ}

section
variable {C C' : CoinSiteAssignment Ω I}

variable (C E) in
@[simps] def widen : CoinSiteAssignment Ω (I ⊕ E) where
  sites := Sum.elim C.sites fun _ => ∅
  spare := Sum.elim C.spare fun _ => ∅
  μ := Sum.elim C.μ fun _ => 1
  swap := Sum.elim C.swap fun _ => CoinSiteAssignment.still Ω
  countable := Sum.forall.2 ⟨C.countable, by simp⟩
  disjoint := Sum.forall.2 ⟨C.disjoint, by simp⟩
  pairwise := by rintro (a | a) (b | b) n; exacts [C.pairwise (by simpa using n), by simp, by simp, by simp]
  μ_pos := by simp [C.μ_pos]
  μ_le := by simp [C.μ_le]
  packing := Sum.forall.2 ⟨C.packing, fun _ => CoinSiteAssignment.isPacking_still⟩
  on_swap := Sum.forall.2 ⟨C.on_swap, fun _ => Class.comap _ (Class.bot _)⟩

theorem cls_widen {ι : Type} [Finite ι] {X : Ω.Sub ι} {S} : (widen E C).cls S X ↔ C.cls S.toLeft X := by
  rw [CoinSiteAssignment.cls_iff, CoinSiteAssignment.cls_iff, Sum.forall, and_iff_left fun _ => ⟨CoinSiteAssignment.fits_of_off _ (by simp), by simp⟩]; simp only [mem_toLeft]; rfl

@[simp] theorem all_widen : (widen E C).all = C.all := by ext; simp [CoinSiteAssignment.all]
@[simp] theorem unit_widen (S) : (widen E C).unit S = C.unit S.toLeft := by simp [CoinSiteAssignment.unit, prod_sum_eq_prod_toLeft_mul_prod_toRight]
theorem widen_map (e : SitedFieldEmbedding Ω Ω') : (widen E C).map e = widen E (C.map e) := by apply coins_ext <;> ext1 (k | k) <;> simp [CoinSiteAssignment.still]
theorem widen_copy (g) : (widen E C).copy g = widen E (C.copy g) := by apply coins_ext <;> ext1 (k | k) <;> simp [CoinSiteAssignment.still]

theorem h_widen [Complete Ω] [IsRich Ω] [Fintype I] [Fintype E] {F : Angle.Form (I ⊕ E)} {F' : Angle.Form I} (s : F.weight.IsStable) (s' : F'.weight.IsStable)
    (c : F.coins = F'.coins.map .inl) (e : ∀ S, F.log S = F'.log S.toLeft) {X : Cx Ω _} (x : X.In (widen E C).cls) (S θ) :
    ((cond (widen E C)).at F S).h θ (obj _ X) = ((cond C).at F' S.toLeft).h θ (obj C (X.comap (·.disjSum S.toRight) (disjSum_mono_left _))) := by
  have k (T : Finset I) : T.map .inl ∪ disjSum ∅ S.toRight = T.disjSum S.toRight := by ext (a | a) <;> simp
  rw [h_at x s, h_at (fun n T => by simpa using cls_widen.1 (x n (T.disjSum S.toRight))) s',
    CoinSiteAssignment.rank_comap (S₀ := disjSum ∅ S.toRight) .inl (stable_on s S) (stable_on s' S.toLeft) (by simp) (fun T => ?_) (fun T => ?_) x]
  · simp only [k, unit_widen, toLeft_disjSum, unit_empty, div_one]; rfl
  · rw [k]; simp [on, e, c, Finset.ext_iff]
  · simp [on, c, Finset.ext_iff]; exact fun x a _ => ⟨x, a⟩
end

variable (h n s) in
abbrev Big := Coin h n s ⊕ Fin h × Bool

@[simps] def spot (a : Bool) : Fin h ↪ Big h n s := ⟨fun b => .inr (b, a), fun _ _ => by simp⟩

def place (pick : Fin h → Fin n) : Finset (Fin h × Fin s ⊕ Fin h) →o Finset (Big h n s) :=
  ⟨fun v => (v.toLeft.map (picked pick)).disjSum (v.toRight ×ˢ {false}), fun _ _ l => disjSum_mono (by gcongr) (by gcongr)⟩

variable {pick : Fin h → Fin n} {v : Finset (Fin h × Fin s ⊕ Fin h)} {C : CoinSiteAssignment Ω (Coin h n s)} {G : Cx Ω (Finset (Coin h n s))} {P : Class Ω}

@[simp] theorem toLeft_place : (place pick v).toLeft = v.toLeft.map (picked pick) := toLeft_disjSum
@[simp] theorem inl_mem_place {k} : .inl k ∈ place pick v ↔ .inl k.1 ∈ v ∧ k.2 = pick k.1.1 := by rw [← mem_toLeft, toLeft_place]; simp
@[simp] theorem inr_mem_place {k} : .inr k ∈ place pick v ↔ .inr k.1 ∈ v ∧ k.2 = false := by
  refine inr_mem_disjSum.trans ?_; simp only [mem_product, mem_toRight, mem_singleton]

variable (G) in
abbrev raise : Cx Ω (Finset (Big h n s)) := (steps Ω .inr (.finRange h)).act (G.comap toLeft toLeft_monotone)

theorem isIn_wide (g : G.In (C.within P)) : (G.comap toLeft toLeft_monotone).In ((widen (Fin h × Bool) C).within P) :=
  fun n _ => ⟨cls_widen.2 (g n _).1, (g n _).2⟩

theorem isIn_raise (g : G.In (C.within P)) : (raise G).In ((widen _ C).within P) := isIn_steps (m := monotone_id) (isIn_wide g)

theorem size_raise_le (S) : (raise G).size S ≤ G.size S.toLeft := by
  have t (X : Cx Ω Unit) : X.In fun _ => ⊤ := fun _ _ => trivial
  obtain ⟨φ, e⟩ : ∃ φ : QuasiIsoClass (fun _ : Unit => (⊤ : Class Ω)) → ℝ, ∀ X, φ (cl _ X) = X.size () :=
    ⟨_, fun X => QuasiIsoClass.lift_cl (·.size ()) (fun _ _ _ _ _ q => size_eq q _) (t X)⟩
  have u : φ ∘ Triangles.shift.symm = φ := funext fun X => by obtain ⟨X, x, rfl⟩ := X.exists_eq; simp [unshift_cl x, e]
  have := congrArg φ (cl_steps (k := .inr) (l := .finRange h) (G := G.comap toLeft toLeft_monotone) (S := S) (monotone_const (c := S)) (t _) (by simp))
  rw [e] at this; refine this.trans_le ?_; split
  · exact ((congrFun (Function.iterate_invariant u _) _).trans (e _)).le
  · rw [zero_eq_cl, e, size_eq_zero.2 (by simp)]; exact G.size_nonneg _

theorem plain_inl (J : Finset I) (τ : ℂ) (S : Finset (I ⊕ E)) : (Form.plain (J.map .inl) fun _ => τ).log S = (Form.plain J fun _ => τ).log S.toLeft := by simp

variable [Complete Ω] [IsRich Ω]

theorem h_pin (p : 0 < γ) (g : G.In C.cls) (Q) (T : Finset (Fin h)) (θ) :
    ((cond (widen _ C)).σ (pin ((wide .inl (spot true) γ Q).on (place pick v)) (univ.map (spot true)) (T.map (spot true)))).h θ (obj _ (raise G)) =
      if T = v.toRight then ((cond C).at (vertex (.refl _) γ Q T) (v.toLeft.map (picked pick))).h θ (obj C G) else 0 := by
  have st := (isHeavy_vertex_of_pos (I := Big h n s) .inl Q T p).stable
  let m := ∑ b, if b ∈ T then 0 else 1
  let V : Angle.Form (Big h n s) := vertex .inl γ Q T + const (m * -(π * Complex.I))
  let W : Angle.Form (Big h n s) := wide .inl (spot true) γ Q
  have e : Angle.Same (V.on (T.map (spot true) ∪ place pick v)) (pin (W.on (place pick v)) (univ.map (spot true)) (T.map (spot true))) := fun S => by
    have k : S \ V.coins = (T.map (spot true) ∪ place pick v) \ V.coins ↔
        (∀ k ∈ univ.map (spot true), k ∈ S ↔ k ∈ T.map (spot true)) ∧ S \ W.coins = place pick v \ W.coins := by
      rw [Angle.sdiff_eq_iff, Angle.sdiff_eq_iff]; simp [V, W, forall_and]; tauto
    by_cases c : ∀ k ∈ univ.map (spot true), k ∈ S ↔ k ∈ T.map (spot true)
    · have : W.log S = V.log S := by
        simp at c; simp [V, W, c, m, sum_mul, -mul_neg]
      simp only [pin, on, k, eq_true c, this]; simp
    · simp only [pin, on, k, eq_false c]; simp
  have z (R : Finset (Coin h n s)) (X : Finset (Fin h × Bool)) : (R.disjSum X).toLeft = R := toLeft_disjSum
  have same (X : Finset (Fin h × Bool)) : (G.comap toLeft toLeft_monotone).comap (·.disjSum X) (disjSum_mono_left _) = G := by simp only [Cx.comap, z]
  rw [← e.σ_eq _ (stable_on (stable_add_const st _) _), ← Conditions.at, at_add_const _ st, rot_h,
    h_widen st (isHeavy_vertex_of_pos (.refl _) Q T p).stable (by simp) (by simp [vertex]) (in_cls (isIn_raise (in_top g))), obj,
    cl_steps (S := T.map (spot true) ∪ place pick v) _ (by rw [same]; exact in_top g) (by simp), same,
    show (T.map (spot true) ∪ place pick v).toLeft = v.toLeft.map (picked pick) by ext; simp]
  generalize (cond C).at _ _ = σ
  have it (m : ℕ) (X) : σ.h (θ + m * π) (Triangles.shift.symm^[m] X) = σ.h θ X := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', h_unshift, ← ih]; push_cast; ring_nf
  split_ifs with a b b
  · simpa [← Fin.sum_univ_def] using it m _
  · exact (b (by simpa [Finset.ext_iff] using a)).elim
  · exact (a (by simp [b])).elim
  · simp [Angles.h, σ.χ_zero]

theorem h_raise (p : 0 < γ) (g : G.In C.cls) (Q θ) : ((cond (widen _ C)).at (wide .inl (spot true) γ Q) (place pick v)).h θ (obj _ (raise G)) =
    ((cond C).at (vertex (.refl _) γ Q v.toRight) (v.toLeft.map (picked pick))).h θ (obj C G) := by
  let S := steps Ω (.inr : _ ↪ Big h n s) (.finRange h)
  obtain ⟨F, e⟩ : ∃ F : QuasiIsoClass (C.within ⊤) → QuasiIsoClass ((widen _ C).within ⊤), ∀ {G}, G.In (C.within ⊤) → F (cl _ G) = obj _ (raise G) := by
    refine ⟨QuasiIsoClass.lift (fun G => obj _ (raise G)) fun A G f a g q => ?_, fun g => QuasiIsoClass.lift_cl _ _ g⟩
    refine Cx.Hom.IsQuasi.cl_eq (f := S.actHom (f.comap ..)) (Cx.Hom.isQuasi_iff.2 fun m R => size_eq_zero.1 ?_ m) (isIn_raise a) (isIn_raise g)
    rw [← size_eq (S.coneIso _).isQuasi]
    exact ((size_raise_le (G := f.cone) R).trans (size_eq_zero.2 fun _ => Cx.Hom.isQuasi_iff.1 q ..).le).antisymm (Cx.size_nonneg ..)
  have l := le_pins (cond (widen _ C)) (stable_on (stable_wide .inl (spot true) Q p (by simp)) (place pick v)) (univ.map (spot true))
  have k {G} (g : G.In C.cls) := eq_of_h (r := 1) (E := obj _ (raise G)) (E' := obj C G)
    (σ := ∑ R ∈ (univ.map (spot true)).powerset, (cond (widen _ C)).σ (pin ((wide .inl (spot true) γ Q).on (place pick v)) (univ.map (spot true)) R))
    (ρ := (cond C).at (vertex (.refl _) γ Q v.toRight) (v.toLeft.map (picked pick))) fun θ => by
      rw [show (univ.map (spot true : _ ↪ Big h n s)).powerset = univ.map (mapEmbedding (spot true)).toEmbedding by ext; simp [subset_map_iff, eq_comm]]
      simp [h_pin p g]
  have := χ_eq_of_le (ρ := (cond (widen _ C)).at (wide .inl (spot true) γ Q) (place pick v))
    ((isHeavy_vertex_of_pos (.refl _) Q v.toRight p).cuts (cond C) (v.toLeft.map (picked pick))) F (fun t => ?_) (fun X => ?_) (fun θ X => ?_)
  · simp only [Angles.h, ← this, e (in_top g)]
  · obtain ⟨A, G, f, a, g, rfl, rfl, rfl⟩ := QuasiIsoClass.exists_hom t
    rw [e a, e g, e (a.cone g f)]; convert (S.actHom (f.comap ..)).tri (isIn_raise a) (isIn_raise g) using 1
    exact (S.coneIso (f.comap toLeft toLeft_monotone)).isQuasi.cl_eq (isIn_raise (a.cone g f)) ((isIn_raise a).cone (isIn_raise g) _)
  · obtain ⟨G, g, rfl⟩ := X.exists_eq
    rw [e g]; exact (l.1 _).trans ((k (in_cls g)).1.trans (by simp))
  · obtain ⟨G, g, rfl⟩ := X.exists_eq
    rw [e g]; exact (l.2 _ _).trans_eq (((k (in_cls g)).2 θ).trans (one_mul _))

theorem mass_wide (p : 0 < γ) (g : G.In C.cls) (Q S) :
    ((cond (widen _ C)).at (wide .inl (spot true) γ Q) S).mass (obj _ (G.comap toLeft toLeft_monotone)) ≤
      γ ^ h * ((cond C).at (Form.plain Q fun _ => bias γ) S.toLeft).mass (obj C G) := by
  have x := in_cls (isIn_wide (in_top g))
  have := mass_wide_le .inl (spot true) Q (cond (widen _ C)) p (by simp) (disjoint_empty_left _) S (E := obj _ (G.comap toLeft toLeft_monotone)) fun b w st => ?_
  · rw [show (delta ∅ : Angle.Form (Big h n s)) = 0 from rfl, zero_add, zero_add] at this
    refine this.trans_eq ?_
    simp only [mass, h_widen (isHeavy_plain_const (Q.map .inl) p).stable (isHeavy_plain_const Q p).stable rfl (plain_inl Q _) x]
    simp only [Cx.comap, toLeft_disjSum, show (S \ univ.map (spot true)).toLeft = S.toLeft by ext; simp]
  generalize hk : (spot true b : Big h n s) = k
  refine le_antisymm ((mass_mono (le_pins _ ((stable_delta _).mul _ st) {k}ᶜ) _).trans ?_) (mass_nonneg ..)
  rw [sum_mass]; refine sum_nonpos fun R r => ?_
  replace r : k ∉ R := by simpa using r
  have sd := stable_on (stable_delta {k}) R
  have e : Angle.Same (((delta {k}).on R).turn (w R).1 (w R).2) (pin ((delta {k}).weight.mul w {k}) {k}ᶜ R) := fun T => by
    rw [on_eq, delta_coins, sdiff_singleton_eq_erase, erase_eq_of_notMem r]
    simp only [pin, show (∀ j ∈ ({k}ᶜ : Finset _), j ∈ T ↔ j ∈ R) ↔ T \ {k} = R by simp only [Finset.ext_iff, mem_compl]; grind]
    by_cases e : T \ {k} = R <;> simp [Weight.turn, Weight.mul, Weight.single, e, mul_comm]
  have z := mass_delta_le_size (l := [k]) (y := ⊤) (S := R) (by simp) (by simpa) (by simp [← hk]) x
  rw [koszul_cons, koszul_nil, size_eq_zero.2 fun m => Cx.Hom.isQuasi_iff.1 (.of_iso 1 (by simp [Cx.arrow]) (by simp [Cx.arrow]) fun {_ T _} i => ?_) m R, zero_div] at z
  · have z (θ) := (((cond _).at _ _).h_le_mass θ _ |>.trans z).antisymm (h_nonneg ..)
    simp only [Angles.h, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Conditions.at] at z
    simp [← e.σ_eq _ (sd.turn _ (stable_nonneg st R)), mass, Angles.h, Conditions.χ_turn _ _ _ _ sd (stable_nonneg st R), ← mul_add, add_sub_right_comm, z]
  simpa [← hk, show (T.erase (.inr (b, true))).toLeft = T.toLeft by ext; simp] using i

end SteinbergForms.Descent.Sample
