import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Chart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Volume

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Line Set Filter Topology
open Near.Line (pt)

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {u : P × ℝ → ℝ} {A B : P → ℝ} {a b c : ℝ}

theorem Line.isConvex_map {π : P' → P} (h : ∀ {A}, IsConvex A → IsConvex (A ∘ π)) (c : IsConvex u) : IsConvex (u ∘ Prod.map π id) := .of_limit fun ε z => by
  obtain ⟨M, l⟩ := (h isConvex_majorant).exists_size
  obtain ⟨δ, p, s⟩ := exists_pos_mul_lt z (M + 1)
  obtain ⟨ι, _, _, A, t, c, n⟩ := exists_net c δ p
  refine ⟨_, .sup' Finset.univ_nonempty fun i _ => (isConvex_fst (h (c i))).add (isConvex_snd (t i)), .symm fun x => (n.abs_le (π x.1, x.2)).trans ?_⟩
  have := majorant_pos x
  grw [← s, mul_right_comm, mul_comm _ δ]
  exact mul_le_mul_of_nonneg_left (by simp only [majorant_eq]; linarith! [l.le x.1, majorant_pos x.1, mul_nonneg l.nonneg (abs_nonneg x.2)]) p.le

theorem Line.exists_approx : ∃ f : ℝ →+ ℕ → ℚ, (∀ (q : ℚ) n, f q n = q) ∧ ∀ c, Tendsto (fun n => (f c n : ℝ)) late (𝓝 c) := by
  choose q _ _ lim using Real.exists_seq_rat_strictAnti_tendsto
  obtain ⟨l, one⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  let B := Module.Free.chooseBasis ℚ ℝ
  have h c : Tendsto (fun n => (B.constr ℚ (q <| B ·) c n : ℝ)) atTop (𝓝 c) := by
    induction B.mem_span c using Submodule.span_induction with
    | mem _ m => obtain ⟨i, rfl⟩ := m; simpa using lim _
    | zero => simp
    | add _ _ _ _ a b => simpa using a.add b
    | smul r _ _ a => simp only [map_smul]; simpa [Rat.smul_def] using a.const_mul (r : ℝ)
  generalize B.constr ℚ (q <| B ·) = f at h
  have k (r : ℚ) : l r = r := by rw [← Rat.smul_one_eq_cast, map_smul, one, smul_eq_mul, mul_one]
  refine ⟨.mk' (fun c n => l c + f (c - l c) n) fun a b => by ext; simp; ring, by simp [k], fun c => ?_⟩
  simpa using ((h (c - l c)).const_add (l c : ℝ)).mono_left Nat.hyperfilter_le_atTop

namespace Model
variable (X : Model P d) {X' : Model P' d'} {π : P' → P}

irreducible_def slow (n : ℕ) : Slow (rational X.k X.F ℚ) (X.chart n) fun Q => X.lineVol (Q ∘ X.lineVal n) := (nonempty_slow _ _ (X.isVolume n)).some

@[simps vol weak] def line : Model (P × ℝ) (d + 1) where
  k := X.k
  F := (rational X.k X.F ℚ).G
  E n := X.E n × ℚ
  chart n := (X.slow n).chart
  val := X.lineVal
  unit := X.lineVal_mem
  mono {m n} l := let ⟨f, h, e⟩ := X.mono l
    ⟨f.prodMap (.id ℚ), ⟨fun φ => congrArg ((rational X.k X.F ℚ).term φ.2) (h.x φ.1), ((X.slow n).tendsto_emb_image_sections.comp h.base).congr (by simp)⟩,
      fun p => AddMonoidHom.ext fun φ => by simp [← e]⟩
  weak x := X.weak x.1 + |x.2|
  le_weak x := add_le_add_left (X.le_weak x.1) _
  dense c ε z := by
    have p := div_pos z three_pos
    obtain ⟨ι, _, _, A, t, c, net⟩ := exists_net c _ p
    choose Q h using fun i => X.exists_near (c i)
    choose q r using fun i => exists_rat_near (t i) p
    obtain ⟨n, l⟩ := (eventually_all.2 fun i => (h i).lim _ p).exists
    have e i (x : P × ℝ) := abs_le.1 (show |(t i - q i) * x.2| ≤ ε / 3 * |x.2| by grw [abs_mul, r])
    have w (x : P × ℝ) := And.intro (mul_pos z (majorant_pos x)) (mul_le_mul_of_nonneg_left (X.le_weak x.1) z.le)
    simp only [majorant_eq, abs_le] at net w l
    refine ⟨n, _, .fun_finsetSup' Finset.univ_nonempty fun i _ => (((h i).polytope n).comp (.inl ..)).fun_add (isPolytope_unit (0, q i)), fun x => ?_⟩
    simpa using IsNet.abs_le (W := fun x => ε * (X.weak x.1 + |x.2|)) (A := fun i p => Q i n (X.val n p)) (s := (q ·))
      ⟨fun i x => by linarith [net.le i x, e i x, l i x.1, w x], fun x => (net.ge x).imp fun i k => by linarith [e i x, l i x.1, w x]⟩ x
  vol := X.lineVol
  vol_eq := (X.slow _).vol_eq
  vol_near {u} c ε z := by
    by_contra! h
    choose v k l far using fun n : ℕ => h (1 / (n + 1)) (by positivity)
    have : X.Tends atTop v u := ⟨k, c, fun δ p => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun n s x => by have := X.weak_pos x.1; grw [l, s]⟩
    exact (this.vol.eventually (eventually_abs_sub_lt _ z)).exists.elim fun n => (far n).not_gt

def toLine : X.Hom X.line (· ∘ Prod.fst) where
  isPull := ⟨fun p => .inl ⟨p.1, fun _ => rfl⟩, isConvex_fst⟩
  change := (rational X.k X.F ℚ).change
  exp n := .inl (X.E n) ℚ
  maps n := ⟨fun _ => ((congrArg (· * _) (rational X.k X.F ℚ).x.map_zero_eq_one).trans (one_mul _)).symm, (X.slow n).axioms.narrow⟩
  val n φ := funext fun p => show X.lineVal n p (φ, 0) = _ by simp
  weak := ⟨1, one_pos, by simp⟩

theorem isUniform_line {n} : Rate.IsUniform (X.chart n).variety → Rate.IsUniform (X.line.chart n).variety := (X.slow n).isUniform

variable {X} in
theorem NearlyContainsPolytopes.line (h : X.NearlyContainsPolytopes) : X.line.NearlyContainsPolytopes := fun D c ε z => by
  have p := div_pos z three_pos
  obtain ⟨ι, _, _, A, t, c, net⟩ := exists_net c _ p
  choose m Q q l using fun i => h (c i) _ p
  obtain ⟨n, le⟩ := Finite.exists_le m
  choose R r eq using fun i => X.exists_isPolytope_comp_val_eq (q i) n
  choose s near using fun i => exists_rat_near (t i) p
  have e i (x : P × ℝ) := abs_le.1 (show |(t i - s i) * x.2| ≤ ε / 3 * |x.2| by grw [abs_mul, near])
  have k i x : R i ((X.lineVal n x).comp (.inl ..)) + X.lineVal n x (0, s i) = Q i (X.val _ x.1) + s i * x.2 := by simpa using congrFun (eq i (le i)) x.1
  have w (x : P) := And.intro (mul_pos z (majorant_pos x)) (mul_le_mul_of_nonneg_left (X.le_weak x) z.le)
  change ∃ n Q, IsPolytope Q ∧ ∀ x, Q (X.lineVal n x) - ε * majorant x ≤ D x ∧ D x ≤ Q (X.lineVal n x) + ε * (X.weak x.1 + |x.2|)
  simp only [majorant_eq] at net ⊢
  exact ⟨n, _, .fun_finsetSup' Finset.univ_nonempty fun i _ => ((r i).comp (.inl ..)).fun_add (isPolytope_unit (0, s i)), fun x =>
    ⟨sub_le_iff_le_add.2 (Finset.sup'_le _ _ fun i _ => by linarith [k i x, net.le i x, e i x, l i x.1, w x.1]),
      (net.ge x).elim fun i g => sub_le_iff_le_add.1 (Finset.le_sup'_of_le _ (Finset.mem_univ i) (by linarith [k i x, e i x, l i x.1, w x.1]))⟩⟩

theorem vol_line (h : HasEnds u a b) : X.line.vol u = ∫ t in a..b, X.vol (slice u t) := X.lineVol_eq h

theorem vol_line_max (x : IsConvex A) (y : IsConvex B) (l : a ≤ b) :
    X.line.vol (fun p => max (A p.1 + a * p.2) (B p.1 + b * p.2)) = (b - a) * ∫ s in (0 : ℝ)..1, X.vol ((1 - s) • A + s • B) := X.lineVol_max x y l

theorem vol_line_pt (x : IsConvex A) (p : 0 ≤ c) : X.line.vol (A ∘ Prod.fst + c • pt) = c * X.vol A :=
  .trans (congrArg X.lineVol (funext fun _ => by simp [pt, mul_max_of_nonneg _ _ p, max_comm])) ((X.lineVol_box x p).trans (by rw [sub_zero]))

variable {X}

def Hom.line (f : X.Hom X' (· ∘ π)) : X.line.Hom X'.line (· ∘ Prod.map π id) where
  isPull := ⟨fun _ => .inl ⟨_, fun _ => rfl⟩, isConvex_map f.isPull.convex⟩
  change := (rational X.k X.F ℚ).lift (rational X'.k X'.F ℚ) f.change
  exp n := (f.exp n).prodMap (.id ℚ)
  maps n := show (X.slow n).chart.Maps (X'.slow n).chart (Rational.lift ..).hom ((f.exp n).prodMap (.id ℚ)) from
    ⟨by simp [monomial, (f.maps n).x], ((X'.slow n).tendsto_emb_image_sections.comp (f.maps n).base).congr (by simp [image_image])⟩
  val n φ := funext fun p => congrArg (· + φ.2 * p.2) (congrFun (f.val n φ.1) p.1)
  weak := let ⟨C, z, l⟩ := f.weak; ⟨C + 1, by positivity, fun p => by
    simp only [Function.comp, line_weak, Prod.map, id] at l ⊢; nlinarith [l p.1, X'.weak_pos p.1, abs_nonneg p.2]⟩

namespace Over

abbrev line (Y : X.Over) : X.line.Over := ⟨Y.K, (rational Y.K Y.F ℚ).G, (rational X.k X.F ℚ).lift _ Y.change⟩

def toLine (Y : X.Over) : Y.tower.Hom Y.line.tower Prod.fst where
  f n := .inl (X.E n) ℚ
  map n :=
    letI R := rational Y.K Y.F ℚ
    have x φ : emb Y.F R.G ((Y.variety n).x φ) = (Y.line.variety n).x (X.toLine.exp n φ) :=
      (Rational.lift_hom_emb ..).symm.trans (congrArg Y.line.change.hom ((X.toLine.maps n).x φ))
    ⟨emb Y.F R.G, R.const, x, Powers.map_mem (Y.variety n).axioms (Y.line.variety n).axioms (emb Y.F R.G) R.const fun D =>
      (Powers.tendsto_monomials (Y.line.variety n).axioms.narrow (fun i => ((X.chart n).finite_grid i D).image (X.toLine.exp n))
        fun _ => forall_mem_image.2 fun _ m G => m.2 (G.comp _)).congr fun i => by
          rw [Pads.pad, image_mul, image_image, image_image]
          exact congrArg₂ _ (image_congr fun _ _ => (x _).symm) ((image_comm (Rational.lift_hom_emb _ R Y.change)))⟩
  excess v _ p := ((rational Y.K Y.F ℚ).change.excess_single v p)
  near {D Q} h := ⟨isConvex_fst h.1, fun n => (h.2 n).comp _, fun ε z => (h.3 ε z).mono fun n l x =>
    show |Q n ((X.lineVal n x).comp (.inl ..)) - _| ≤ _ by grw [Near.Line.pairVal_comp, Function.comp, l, line_weak, ← abs_nonneg, add_zero]⟩
  narrow := by
    obtain ⟨Q, h⟩ := X.exists_near X.isConvex_first
    replace h := sup_of_le_left X.first_nonneg ▸ h.sup .zero
    have z (j : ℕ) : (0 : ℚ) < 1 / (j + 1) := by positivity
    refine ⟨_, _, ?_, fun j => ⟨h.smul (fun _ => (z j).le) tendsto_const_nhds, ?_, ?_⟩, fun U R r =>
      (X.line.tendsto_vol (isConvex_fst h.1) r.1).comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun j => mem_Ioi.2 (Rat.cast_pos.2 (z j))⟩)⟩
    · exact fun i j l n G => mul_le_mul_of_nonneg_right (by gcongr) le_sup_right
    · exact fun n G => mul_nonneg (by positivity) le_sup_right
    · exact (mul_pos (by positivity) (X.chart 0).variety.vol_pos).trans_eq
        (((X.chart 0).variety.vol_smul (X.chart 0).polytope (z j).le).symm.trans (X.vol_eq ((X.chart 0).polytope.ratCast_smul (z j).le)))
    · push_cast; exact tendsto_one_div_add_atTop_nhds_zero_nat

variable (Y : X.line.Over)

def coord : AddChar ℝ Y.Ring :=
  letI f n := (Y.variety n).unit.compAddMonoidHom (.inr (X.E n) ℚ)
  ⟨fun c n => f n (exists_approx.choose c n), funext (by simp), fun _ _ => funext (by simp [AddChar.map_add_eq_mul])⟩

theorem coord_rat (q : ℚ) (n) : Y.coord q n = (Y.variety n).unit ((0, q) : X.E n × ℚ) := congrArg (fun q => (Y.variety n).unit (0, q)) (exists_approx.choose_spec.1 q n)

theorem commute_coord (c) (s : Y.Ring) : Commute (Y.coord c) s := funext fun n => (Y.variety n).commute_unit ..

theorem coord_mem (c : ℝ) : Y.coord c ∈ Y.all.sec (c • Prod.snd) := by
  refine (Tests.Tower.mem_sec (T := Y.tower) (Q := fun n G => G (0, exists_approx.choose c n)) ⟨isConvex_snd c, fun _ => isPolytope_unit _, fun ε z => ?_⟩).2
    (.of_mem fun n => (Y.variety n).unit_mem fun _ => le_rfl)
  filter_upwards [(exists_approx.choose_spec.2 c).eventually (eventually_abs_sub_lt c z)] with n l x
  change |X.lineVal n x (0, _) - c * x.2| ≤ _
  simp [← sub_mul]; gcongr; simp [(X.weak_pos x.1).le]

end Over
end Model
end FormsAsCovers.Summit
