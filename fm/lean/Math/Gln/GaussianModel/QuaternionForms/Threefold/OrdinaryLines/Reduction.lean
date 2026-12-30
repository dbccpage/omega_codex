import Gln.GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Defs
import Gln.GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Independence
import Gln.GaussianModel.QuaternionForms.Threefold.Results
import Gln.GaussianModel.QuaternionForms.Zeros.Series.Theorems

noncomputable section
namespace QuaternionForms.Threefold
open GaussianFoundations.Laurent Walls Variety Set Function Products
open scoped ENNReal NNReal Polynomial

variable {B R R' ι ι' : Type} [NRing B] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] {Z Z' : Variety B R ι} {P : Variety B R' ι'} {i : ι} {x : R}

variable (Z) in
theorem exists_enlargement {χ : Act R' (MvPowerSeries ι B)} {φ : R →ᵣ R'} (inj : Injective χ) (e : (χ.comp φ.toAct).Agrees Z.act) :
    ∃ (P : Variety B R' ι) (π : Z.Hom P), π.base = .id B ∧ π.line = .refl ι ∧ P.act = χ ∧ π.ring = φ := by
  have := Z.hasConst_base
  have : χ.Unital := ⟨by simpa using e.one⟩
  replace e : (germ χ).comap φ = germ Z.act := germ_eq.2 e
  have c : Products.Carries (germ Z.act) (germ χ) (.id B) φ (.refl ι) := ⟨1, by simp [e]⟩
  have a : (germ χ).comap (φ.comp Z.alg) = .of (Series.constHom ι B) := by simp [Germ.comap_comp, e]
  have s : (φ.comp Z.alg).Serves := NHom.serves_of_subring fun P _ m x => by
    obtain ⟨F, l⟩ := exists_frame χ
    obtain ⟨g, d⟩ := exists_apart_copy x F
    refine (P.smul_mem_iff (g := g)).1 (m _ fun G => ?_)
    generalize g • x = r at d
    obtain ⟨g, u, w⟩ := d.exists_away G
    replace u : ∀ s ∈ range F, g s = s := forall_mem_range.2 (Frame.smul_eq_iff.1 u)
    obtain ⟨θ, n, o, s⟩ := (HasConst.serves B).series g _ (fun _ => χ r) (countable_range F) u
    refine ⟨θ, _, n, w, inj ?_⟩
    rw [map_mul, map_mul, (germ_eq.1 a).apply_hom (l.of_frame (apart_frame_iff.2 o)) NHom.toAct_apart.symm, Act.smul_eq_iff.1 (l.fixed u)]
    exact s 0
  exact ⟨mkVariety s χ a (leg Z (.id B) φ) c.fits fun _ _ => c.legs, mkHom c (fun _ => rfl) (fun _ _ _ => param_leg (φ := .id B)) (by simp),
    rfl, rfl, rfl, rfl⟩

theorem exists_quotient {a b : R} {d} {m : ℕ} (p : a ⫫ Z.act) (q : b ⫫ Z.act) (r : d * Z.act a = .X i ^ m) (h : Z.act a ∣ Z.act b) :
    ∃ (R' : Type) (_ : NRing R') (P : Variety B R' ι) (π : Z.Hom P), π.base = .id B ∧ π.line = .refl ι ∧ π.ring a ∣ π.ring b := by
  have x : IsLeftRegular (.X i : MvPowerSeries ι B) := isLeftRegular_iff_right_eq_zero_of_mul.2 (MvPowerSeries.X_mem_nonzeroDivisors (i := i)).1
  have reg : IsLeftRegular (Z.act a) := .of_mul (a := d) (by rw [r]; exact x.pow m)
  obtain ⟨c, h⟩ := h
  obtain ⟨Q, _, χ, φ, z, inj, e, s, -, rfl⟩ := Z.act.exists_adjoin (a := ![a, b]) (d := c) (p.of₂ q (by simp +contextual)) (by simp)
    (fun g e f => reg (by
      obtain ⟨f, k⟩ : g • a = a ∧ g • b = b := by simpa using f
      have := congrArg (g • ·) h
      simp only [smul_mul', ← Act.smul_eq_iff.1 e, f, k] at this
      exact this.symm.trans h))
    fun t _ k => reg (by
      obtain ⟨f, k⟩ : Commute t (Z.act a) ∧ Commute t (Z.act b) := ⟨k 0, k 1⟩
      simp only [← mul_assoc, ← f.eq]; rw [mul_assoc, ← h, k.eq])
  obtain ⟨P, π, b, l, -, rfl⟩ := exists_enlargement Z inj e
  exact ⟨_, _, P, π, b, l, z, inj (by rw [map_mul, e.apply_hom (a := a) (s.apply 0) p, ← h]; exact e.apply_hom (s.apply 1) q)⟩

variable (Z i x) in
structure ActsAsVariable : Prop where
  fixed (g : 𝔖) : g • x = x
  act : Z.act x = .X i

theorem ActsAsVariable.map (h : ActsAsVariable Z i x) (π : Z.Hom P) : ActsAsVariable P (π.line i) (π.ring x) :=
  let ⟨g, _, e⟩ := π.act_ring
  ⟨fun g => by rw [← map_smul, h.fixed], by simp [e x (.of_fixed h.fixed), Act.smul_apply, h.fixed, h.act]⟩

theorem ActsAsVariable.germ_eq (h : ActsAsVariable Z i x) : (germ Z.act).comap (Free.lift x h.fixed) = .of (Free.lift (.X i) (by simp)) := Free.germ_ext (by simp [h.act])

theorem IsOrdinary.map (h : IsOrdinary Z i) (π : Z.Hom P) : IsOrdinary P (π.line i) := by
  obtain ⟨x, f, a, p, h⟩ := h
  obtain ⟨f, a⟩ := (ActsAsVariable.mk f a).map π
  refine ⟨_, f, a, π.param.2 ⟨x, p, rfl⟩, fun n ξ q => ?_⟩
  obtain ⟨a, r, rfl⟩ := π.param.1 q
  obtain ⟨p, rfl⟩ := h _ _ r
  exact ⟨p, (map_aeval ..).symm⟩

theorem param_dvd {n ξ} (h : Z.Param i n ξ) (p : ξ ⫫ Z.act) :
    (∃ d m, Z.act ξ * d = .X i ^ m ∧ d * Z.act ξ = .X i ^ m) ∧ ∃ m : ℕ, .X i ∣ Z.act ξ ^ m := by
  obtain ⟨_, ⟨k, _, c, f, h, rfl⟩, e⟩ := h.exists_isVar p
  obtain ⟨m, d, s⟩ := h.dvd
  obtain ⟨m', s'⟩ := h.nilpotent
  obtain ⟨_, _, _, D, -⟩ := Resultant.variable_division h
  have t : d * f = .X ^ m := sub_eq_zero.1 (D.regular (by rw [mul_sub, ← mul_assoc, ← s, (PowerSeries.commute_X_pow f m).eq, sub_self]))
  exact ⟨⟨Series.inVar i (c.series d), m, by rw [e, ← map_mul, ← map_mul, ← s]; simp, by rw [e, ← map_mul, ← map_mul, t]; simp⟩,
    m', by simpa [e] using map_dvd (Series.inVar i) (map_dvd c.series s')⟩

variable (Z i x) in
def Comparable : Prop := (∃ C : ℝ≥0, ∀ z, Z.depth i z ≤ C * z.len x) ∧ ∃ C : ℝ≥0, ∀ z : Pt R, z.len x ≤ C * Z.depth i z

theorem Comparable.map (h : Comparable Z i x) (π : Z.Hom P) : Comparable P (π.line i) (π.ring x) :=
  ⟨h.1.imp fun _ l z => π.depth_eq i z ▸ l _, h.2.imp fun _ l z => π.depth_eq i z ▸ l (z.comap π.ring)⟩

variable (Z i) in
theorem exists_variable : ∃ (R' : Type) (_ : NRing R') (P : Variety B R' ι) (π : Z.Hom P) (x : R'),
    π.base = .id B ∧ π.line = .refl ι ∧ ActsAsVariable P i x ∧ Comparable P i x := by
  obtain ⟨R₁, _, χ, φ, x, inj, e, -, s, a⟩ := Z.act.exists_adjoin (a := fun _ : Unit => 0) (d := .X i) (.of_fixed fun _ => by ext; simp) (by simp)
    (by simp) fun t _ _ => MvPowerSeries.commute_X t i
  obtain ⟨Z₁, π₁, b₁, l₁, rfl, -⟩ := exists_enlargement Z inj e
  have h : ActsAsVariable Z₁ i x := by
    refine ⟨fun g => ?_, a⟩
    obtain ⟨k, f, t⟩ := s.exists_away x
    rw [show k • x = x from inj (by simp [Act.smul_eq_iff.1 f, a])] at t
    exact t.fixed g
  obtain ⟨ξ, n, -, p⟩ := Z₁.exists_params i
  obtain ⟨g, s⟩ := exists_apart_copy (ξ 0) Z₁.act
  replace p := (p 0).1.smul g
  obtain ⟨d, m, r, r'⟩ := (param_dvd p s).1
  obtain ⟨R₂, _, Z₂, π₂, b₂, l₂, c, e₂⟩ := exists_quotient (b := x ^ m) s (pow_apart (.of_fixed h.fixed)) r'
    ⟨d, by rw [r, ← a]; exact map_pow Z₁.act.toRingHom ..⟩
  replace p := π₂.param.2 ⟨_, p, rfl⟩
  replace h := h.map π₂
  rw [map_pow] at e₂
  generalize π₂.ring (g • ξ 0) = η at p e₂
  obtain ⟨g, s⟩ := exists_apart_copy η Z₂.act
  obtain ⟨m', r⟩ := (param_dvd (p.smul g) s).2
  obtain ⟨R₃, _, Z₃, π₃, b₃, l₃, c', e₃⟩ := exists_quotient (b := (g • η) ^ m') (d := 1) (m := 1) (.of_fixed h.fixed) (pow_apart s)
    (by rw [one_mul, pow_one, h.act]) (by rwa [h.act, ← Act.coe_toRingHom, map_pow])
  have len := (π₃.param.2 ⟨_, p, rfl⟩).len_eq
  replace h := h.map π₃
  simp only [l₂, l₃, Embedding.refl_apply] at h len
  have pow (z : Pt R₃) (a) (k : ℕ) : z.len (a ^ k) = k * z.len a := by induction k <;> simp [pow_succ, add_mul, *]
  refine ⟨_, _, Z₃, π₃.comp (π₂.comp π₁), _, by simp [b₁, b₂, b₃], by simp [l₁, l₂, l₃], h, ⟨(n 0)⁻¹ * m, fun z => ?_⟩, m' * n 0, fun z => ?_⟩
  · have := congrArg (fun a => z.len (π₃.ring a)) e₂
    simp only [map_pow, map_mul, pow, Pt.len_mul, len] at this
    rw [ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc, this, mul_add, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ p.pos.ne']; simp
  · have := congrArg z.len e₃
    simp only [map_pow, map_smul, Pt.len_smul, pow, Pt.len_mul, len] at this
    simp [mul_assoc, this]

variable (B x) in
def Powers (n : ℝ≥0) (ξ : R) : Prop := ∃ p : ℤ[X], (∃ m : ℕ, n = m ∧ SeriesFamily.IsMonomial B m p) ∧ p.aeval x = ξ

variable [Nontrivial B]

theorem powers_self : Powers B x 1 x := ⟨.X, ⟨1, by simp, one_pos, by simp, by simp, by simp⟩, Polynomial.aeval_X x⟩

theorem ActsAsVariable.exists_exchange (h : ActsAsVariable Z i x) (c : Comparable Z i x) : ∃ Z', Exchange Z' Z i ∧ Z'.Param i = Powers B x := by
  classical
  have := Z.hasConst_base
  let L := update (leg Z (.id B) (.id R)) i ⟨Z.k i, Free, seriesLine _, Z.const i, Free.lift x h.fixed⟩
  have r : Products.Carries (germ Z.act) (germ Z.act) _ _ _ := .refl
  let Z' := mkVariety Z.serves Z.act (germ_alg Z) L (fun j => by
    obtain rfl | o := eq_or_ne j i
    · simp only [L, update_self]; exact ⟨1, by rw [one_smul]; exact Free.germ_ext (by simp [seriesLine, h.act, Free.series, PowerSeries.X]; rfl)⟩
    · simp only [L, update_of_ne o]; exact r.fits j) fun j k n => by
      have a j : (germ Z.act).comap (L i).incl ⫫ (germ Z.act).comap (L j).incl := by rw [show L i = _ from update_self .., h.germ_eq]; apart
      obtain rfl | o := eq_or_ne i j
      · exact a k
      obtain rfl | o' := eq_or_ne i k
      · exact (a j).symm
      beta_reduce
      rw [show L j = _ from update_of_ne o.symm .., show L k = _ from update_of_ne o'.symm ..]; exact r.legs n
  have p : Z'.Param i = Powers B x := by
    change (L i).Param = _
    simp only [L, update_self]
    exact funext₂ fun n ξ => propext (exists_congr fun p => and_congr_left' (isParam_poly (Z.const i)))
  have d z : Z'.depth i z = z.len x := by simp [Param.len_eq (p ▸ powers_self) z]
  refine ⟨Z', ⟨rfl, rfl, fun {j} o => ?_, by simpa only [d] using c.1, by simpa only [d] using c.2⟩, p⟩
  change _ = (L j).Param
  ext; simp [L, update_of_ne o, param_leg]

variable {y : Pt B} [y.IsAnchored]

open Circles in
theorem Exchange.Ω_eq (X : Exchange Z' Z i) (h : ActsAsVariable Z i x) (k : Comparable Z i x) (p : Z'.Param i = Powers B x) {c φ f g}
    (t : Tests (Z.coords y) φ (.mul f g ::ₘ c)) : Z'.Ω y (c.map (.comap (X.map y))) (φ ∘ X.map y) (f ∘ X.map y) (g ∘ X.map y) = Z.Ω y c φ f g := by
  rw [Circles.Ω_eq, Circles.Ω_eq]
  congr 1; ext u
  have t' := t.comap X.pulls (X.map y).isProperMap
  rw [Multiset.map_cons] at t'
  obtain ⟨P, π, σ, I, -⟩ := Circles.exists_pair ⟨Z⟩ u.V
  obtain ⟨P', Y, q⟩ := (h.map π.hom).exists_exchange (k.map π.hom)
  have a : germ Z.act = germ Z'.act := germ_eq.2 (X.act ▸ .refl _)
  have b : germ P.Z.act = germ P'.act := germ_eq.2 (Y.act ▸ .refl _)
  let π' : Z'.Hom P' := mkHom (a ▸ b ▸ carries π.hom) (X.alg ▸ Y.alg ▸ π.hom.ring_alg) (fun j n ξ => by
    obtain rfl | o := eq_or_ne j i
    · simp only [p, q, Powers, ← map_aeval, exists_exists_and_eq_and]
    · rw [← X.param o, ← Y.param (π.hom.line.injective.ne o)]; exact π.hom.param)
    fun j o n ξ r => Y.act ▸ hom_clears π.hom o (n := n) (Y.param (fun e => o ⟨i, e.symm⟩) ▸ r)
  let σ' : u.V.Z.Hom P' := mkHom (b ▸ carries σ.hom) (Y.alg ▸ σ.hom.ring_alg) (fun j n ξ => Y.param (I.indep.line i j).symm ▸ σ.hom.param)
    fun j o n ξ r => Y.act ▸ by
      obtain rfl | o' := eq_or_ne j (π.hom.line i)
      · obtain ⟨p, -, rfl⟩ := q ▸ r
        exact fun a => clears_of_germ (f := Free.lift _ (h.map π.hom).fixed) (by rw [(h.map π.hom).germ_eq]; apart) a (.of p)
      · exact hom_clears σ.hom o (n := n) (Y.param o' ▸ r)
  have I' : IsPair (V := ⟨Z'⟩) (W := u.V) (P := ⟨P'⟩) ⟨π', π.base, π.point⟩ ⟨σ', σ.base, σ.point⟩ :=
    ⟨indep_iff.2 (b ▸ indep_iff.1 I.indep), I.dim⟩
  refine ((symbol Z' t').le_join (b := u) I').Γ_eq.symm.trans (.trans ?_ ((symbol Z t).le_join (b := u) I).Γ_eq)
  let s := (symbol Z t).join u I
  refine .trans ?_ (Y.inter_eq (tmul s.left s.right s.testsSymbol))
  simp only [s, symbol, Symbol.Γ, Symbol.join, Multiset.map_cons, Multiset.map_add, Circles.map_comap]; rfl

theorem exists_ordinary (Z : Variety B R ι) (s : Finset ι) : ∃ (R' : Type) (_ : NRing R') (P : Variety B R' ι) (p : P.space y → Z.space y),
    (∀ i ∈ s, IsOrdinary P i) ∧ Pulls p (P.coords y) (Z.coords y) ∧ IsProperMap p ∧
      ∀ c φ f g, Tests (Z.coords y) φ (.mul f g ::ₘ c) → P.Ω y (c.map (.comap p)) (φ ∘ p) (f ∘ p) (g ∘ p) = Z.Ω y c φ f g := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨_, _, Z, id, by simp, .of_subset subset_rfl, isProperMap_id, fun c _ _ _ _ => by
      rw [Multiset.map_congr rfl (g := id) (by rintro (_ | _) _ <;> rfl), Multiset.map_id]; rfl⟩
  | cons i s o h =>
    obtain ⟨_, _, Z₁, p, h, a, b, e⟩ := h
    obtain ⟨_, _, Z₂, π, x, base, l, v, k⟩ := exists_variable Z₁ i
    obtain ⟨P, X, q⟩ := v.exists_exchange k
    have z := Hom.comap_eq base y
    have onto : Surjective π.line := l ▸ surjective_id
    refine ⟨_, _, P, (p ∘ π.map z) ∘ X.map y, (Finset.forall_mem_cons ..).2 ⟨?_, fun j m => ?_⟩, (a.comp (π.pulls z)).comp X.pulls,
      (b.comp (π.isProperMap z onto)).comp (X.map y).isProperMap, fun c φ f g t => ?_⟩
    · exact ⟨x, v.fixed, X.act ▸ v.act, q ▸ powers_self, fun n ξ r => (q ▸ r : Powers B x n ξ).imp fun _ => And.right⟩
    · have := (h j m).map π
      rw [l] at this
      simpa only [IsOrdinary, Embedding.refl_apply, X.act, X.param (ne_of_mem_of_not_mem m o)] using this
    · have t₁ := t.comap a b
      have t₂ := t₁.comap (π.pulls z) (π.isProperMap z onto)
      simp only [Multiset.map_cons] at t₁ t₂
      have := (X.Ω_eq v k q t₂).trans (π.Ω_map z onto t₁)
      rw [show y.rot π.base = .refl by simp [base], e _ _ _ _ t, Circles.map_comap, Circles.map_comap] at this
      exact this

end QuaternionForms.Threefold
