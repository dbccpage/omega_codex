import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Tower
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.DirectImage
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.CentralChargeLift

noncomputable section

namespace FormsAsCovers.Near.Line
open GaussianFoundations.Laurent Filter Topology Grand.Limit FormsAsCovers.Graph Tests FormsAsCovers.Near.Lift
open Grand (PolyFun)
open Grand.Variety (late)
open Infinity.Norm (Setup)
variable {K P : Type} [OpField K] {d : ℕ} [Meets d P]

variable (K P) in
def stages : Filter (ℕ → Stage K P) := countableGenerate ((fun v => {S | ∀ᶠ n in late, (S n).Has v}) '' (units P : Set (P → ℝ)))

instance : CountableInterFilter (stages K P) := inferInstanceAs (CountableInterFilter (countableGenerate _))

theorem eventually_stages {p : (ℕ → Stage K P) → Prop} : (∀ᶠ S in stages K P, p S) ↔
    ∃ s ⊆ (units P : Set (P → ℝ)), s.Countable ∧ ∀ S : ℕ → Stage K P, (∀ v ∈ s, ∀ᶠ n in late, (S n).Has v) → p S := by
  refine ⟨fun h => ?_, fun ⟨s, l, c, h⟩ => ((eventually_countable_ball (l := stages K P) c).2 fun v m => CountableGenerateSets.basic ⟨v, l m, rfl⟩).mono h⟩
  obtain ⟨S, l, c, k⟩ := mem_countableGenerate_iff.1 h
  choose! u m e using l
  exact ⟨u '' S, Set.image_subset_iff.2 m, c.image u, fun T h => k fun s m => e m ▸ h _ ⟨s, m, rfl⟩⟩

theorem stages_neBot (h : Stage.Exist K P) : (stages K P).NeBot := ⟨fun e =>
  let ⟨_, l, c, k⟩ := eventually_stages.1 (eventually_false_iff_eq_bot.2 e); (h.stages c l).elim k⟩

variable [Algebra ℚ K] {Y : Tests.Space (P × ℝ)} {Z τ : P × ℝ → ℝ} {H : P → ℝ}

variable (K) in
theorem eventually_convex {t : Set (P × ℝ → ℝ)} (c : t.Countable) (h : ∀ v ∈ t, IsConvex v) :
    ∀ᶠ S in stages K P, ∀ big, ∀ v ∈ t, v ∈ (tower S big).space.Convex :=
  ((eventually_countable_ball c).2 fun v m => eventually_stages.2 (exists_near (h v m))).mono fun _ h _ => h

theorem exists_long (F : Setup Y) (cv : ∀ v ∈ Y.Convex, IsConvex v) (dτ : τ ∈ Y.Div) (nZ : 0 ≤ Z) (cZ : IsConvex Z) {base t : Set (P × ℝ → ℝ)} (cb : base.Countable)
    (dom : ∀ v ∈ base, Y.Dominates Z v) (ct : t.Countable) (sub : ∀ v ∈ t, IsConvex v) (cH : IsConvex H) (pos : 0 < volume (H ⊔ 0)) :
    ∃ H₁, ∀ᶠ S in stages K P, ∃ big, H ∈ (Stage.tower S big).space.Convex ∧
      ∀ N ≥ (1 : ℝ), ∃ m : H₁ + N • Z ∈ (tower S big).space.Convex, IsLongPolar F τ base t ⟨_, m⟩ N := by
  have cF : IsConvex F.H := cv _ (by convert Y.Convex.smul_mem (inv_nonneg.2 zero_le_two) (add_mem F.dom.1 F.dom.2) using 1; module)
  obtain ⟨Mz, lz⟩ : ∃ M, ∀ x, |F.z x| ≤ M * majorant x := let ⟨_, m, _, e⟩ := F.unit; Divisors.exists_le (cv F.z (e ▸ Y.sup_mem m (zero_mem _)))
  obtain ⟨Mτ, lτ⟩ := Submodule.span_induction (s := (Y.Convex : Set (P × ℝ → ℝ))) (p := fun (w : P × ℝ → ℝ) _ => ∃ M, ∀ x, |w x| ≤ M * majorant x)
    (fun v m => Divisors.exists_le (cv v m)) ⟨0, by simp⟩ (fun _ _ _ _ ⟨M, a⟩ ⟨N, b⟩ => ⟨M + N, fun x => (abs_add_le ..).trans (by linarith [a x, b x])⟩)
    (fun (c : ℝ) _ _ ⟨M, a⟩ => ⟨|c| * M, fun x => (abs_mul c _).trans_le (by grw [a x, mul_assoc])⟩) dτ
  let A := insert F.H (insert majorant t)
  have cA : A.Countable := (ct.insert _).insert _
  have all : ∀ v ∈ A, IsConvex v := Set.forall_mem_insert.2 ⟨cF, Set.forall_mem_insert.2 ⟨Divisors.majorant_mem, sub⟩⟩
  obtain ⟨H₀, c₀, k⟩ := Tests.exists_dominates cA all
  choose! c p k using k
  obtain ⟨M, l⟩ := Divisors.exists_le (Divisors.add_mem c₀ cF)
  refine ⟨H₀ + F.H + |M| • majorant + ((H ⊔ 0) ∘ Prod.fst + pt), ?_⟩
  filter_upwards [eventually_stages.2 (Stage.exists_near (K := K) cH), eventually_convex K cA all, eventually_convex K (Set.to_countable {H₀, Z}) (by simp [c₀, cZ]),
    eventually_convex K (cA.image fun v => c v • H₀ - v) (Set.forall_mem_image.2 k), eventually_convex K (cb.image (Z + ·)) (Set.forall_mem_image.2 fun v m => cv _ (dom v m).1),
    eventually_convex K (cb.image (Z - ·)) (Set.forall_mem_image.2 fun v m => cv _ (dom v m).2)] with S ⟨Q, q⟩ mA two rest plus minus
  have big : ∃ D Q, Stage.Near S D Q ∧ 0 < volume (D ⊔ 0) := ⟨H, Q, q, pos⟩
  refine ⟨big, ⟨Q, q⟩, fun N one => ?_⟩
  have pN := one_pos.trans_le one
  have old : H ⊔ 0 ∈ (Stage.tower S big).space.Convex := ⟨_, q.sup .zero⟩
  have size := vol_pt S big old zero_le_one
  have mV := add_mem ((hom S big).convex old) (pt_mem S big)
  rw [one_smul, one_mul] at size
  specialize mA big; specialize two big; specialize rest big; specialize plus big; specialize minus big
  generalize tower S big = T at *
  have m₀ := two H₀ (.inl rfl); have mZ := two Z (.inr rfl); have mF := mA _ (.inl rfl)
  have mR := add_mem (T.space.Convex.smul_mem (abs_nonneg M) (mA _ (.inr (.inl rfl)))) mV
  have mN := add_mem mR (T.space.Convex.smul_mem pN.le mZ)
  have m₁ := add_mem (add_mem m₀ mF) mR
  have m := add_mem m₁ (T.space.Convex.smul_mem pN.le mZ)
  rw [← add_assoc (H₀ + F.H)] at m
  have le : (H ⊔ 0) ∘ Prod.fst + pt ≤ (⟨_, m⟩ : T.space.Convex).1 := fun x => by
    have := mul_nonneg pN.le (nZ x); have := mul_le_mul_of_nonneg_right (le_abs_self M) (majorant_pos x).le; have := neg_le_of_abs_le (l x)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
  have under v (i : v ∈ A) : v ∈ Space.under ⟨_, m⟩ := ⟨c v, add_mem (T.space.Convex.smul_mem (p v i).le m) (mA v i), by
    convert add_mem (rest _ ⟨v, i, rfl⟩) (T.space.Convex.smul_mem (p v i).le (add_mem mF mN)) using 1; dsimp only; module⟩
  refine ⟨m, one, le_trans (fun _ => add_nonneg le_sup_right (le_max_right ..)) le, ?_, fun v i => ⟨mA v (.inr (.inr i)), under v (.inr (.inr i))⟩, ⟨?_, under _ (.inl rfl)⟩,
    ⟨⟨_, Submodule.smul_mem _ (max Mz Mτ) (under _ (.inr (.inl rfl)))⟩, fun x => (le_of_abs_le (lz x)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (majorant_pos x).le),
      fun x => (le_of_abs_le (lτ x)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (majorant_pos x).le)⟩, fun v i => ?_⟩
  · have ⟨⟨_, a⟩, _, b⟩ := And.intro mV m
    exact (pos.trans_eq size.symm).trans_le ((le_of_tendsto_of_tendsto' (T.tendsto a) (T.tendsto (T.sup a b)) fun n => vol_mono _ le_sup_left).trans_eq (congrArg _ (sup_eq_right.2 le)))
  · convert add_mem (T.space.Convex.smul_mem (sub_nonneg.2 F.one_le) m) (add_mem m₀ mN) using 1; dsimp only; module
  have k := T.space.Convex.smul_mem (inv_pos.2 pN).le m₁
  dsimp only; rw [smul_add _ _ (N • Z), inv_smul_smul₀ pN.ne']
  exact ⟨by convert add_mem k (plus _ ⟨v, i, rfl⟩) using 1; module, by convert add_mem k (minus _ ⟨v, i, rfl⟩) using 1; module⟩

theorem exists_module (d : ℕ) : ∃ (L : ℝ) (s : RamanujanBound.Scale (d + 1 + 1)), s.b₀ = 0 ∧ ∀ {K P κ : Type} [OpField K] [Algebra ℚ K] [Meets d P] [Countable κ]
    {Y : Tests.Space (P × ℝ)} {F : Setup Y} {τ W D Z} {u : κ → P × ℝ → ℝ} {π B ζ}, Arch.IsNear F τ W D u π L B ζ → F.C = Cox.const (d + 1 + 1) 0 →
    (∀ v ∈ Y.Convex, IsConvex v) → τ ∈ Y.Div → 0 ≤ Z → (∀ v ∈ {F.z, W ⊔ 0, D} ∪ Set.range u, Y.Dominates Z v) →
    ∃ ε > 0, ∀ {H w : P → ℝ} {a b : P × ℝ → ℝ}, IsConvex H → 0 < volume (H ⊔ 0) → 0 ≤ w → IsConvex a → IsConvex b → a - b = w ∘ Prod.fst - pt ⊓ w ∘ Prod.fst →
    ∃ H₁, ∀ᶠ S in stages K P, ∃ (big : _) (m : H ∈ (Stage.tower S big).space.Convex), ∀ N ≥ (1 : ℝ),
      ∃ (H' : (tower S big).space.Convex) (dom : H ∘ Prod.fst ∈ Space.under H') (a' b' : Space.under H') (V : PolyFun (Space.under H')) (ν : _),
        H'.1 = H₁ + N • Z ∧ a'.1 = N • a ∧ b'.1 = N • b ∧ (∀ g : (frame _ H').nef, V g = (tower S big).vol g) ∧ Represents H' ζ ν ∧
        ∀ e, |e| ≤ ε → ∀ μ, μ = standardChargeRe ((tower S big).whole.axes H') s + (e * N) • ν → (Grand.GradedComplexes.charge s).eval 1 / 2 ≤ μ Lift.point ∧
          ∃ M : Pair (Stage.tower S big) ⟨H, m⟩ (N • w), ∀ g, M.M₀.chi g = μ (.shift (pullDeg (hom S big) dom g + a') V) / μ Lift.point ∧
            M.M₁.chi g = μ (.shift (pullDeg (hom S big) dom g + b') V) / μ Lift.point := by
  obtain ⟨L, s, b₀, h⟩ := exists_slight (d + 1 + 1)
  refine ⟨L, s, b₀, fun {K P κ} _ _ _ _ {Y F τ W D Z u π B ζ} near dim cv dτ nZ dom => ?_⟩
  obtain ⟨ε, pos, t, sub, count, slight⟩ := h near dim
  refine ⟨ε, pos, fun {H w a b} cH vol nw ca cb eq => ?_⟩
  have cZ : IsConvex Z := have k := dom F.z (by simp)
    cv _ (by convert Y.Convex.smul_mem (inv_nonneg.2 zero_le_two) (add_mem k.1 k.2) using 1; module)
  obtain ⟨H₁, long⟩ := exists_long (K := K) F cv dτ nZ cZ ((Set.to_countable _).union (Set.countable_range u)) dom (((count.insert (H ∘ Prod.fst)).insert b).insert a)
    (by simp only [Set.forall_mem_insert]; exact ⟨ca, cb, Gen.old cH, fun v m => cv v (sub m)⟩) cH vol
  refine ⟨H₁, long.mono fun S ⟨big, m, long⟩ => ⟨big, m, fun N one => ?_⟩⟩
  obtain ⟨m', k⟩ := long N one
  obtain ⟨ν, rep, slight⟩ := slight (T := tower S big) (H := ⟨_, m'⟩) (N := N) { k with rich v m := k.rich v (.inr (.inr (.inr m))) }
  have pN := zero_le_one.trans one
  have dom := (k.rich _ (.inr (.inr (.inl rfl)))).2
  let deg v m : (frame (tower S big) ⟨_, m'⟩).nef := ⟨⟨N • v, Submodule.smul_mem _ N (k.rich v m).2⟩, (tower S big).space.Convex.smul_mem pN (k.rich v m).1⟩
  refine ⟨⟨_, m'⟩, dom, deg a (.inl rfl), deg b (.inr (.inl rfl)), _, ν, rfl, rfl, rfl, (Lift.exists_vol k.nonneg).choose_spec, rep, ?_⟩
  rintro e l _ rfl
  have ab x : b x ≤ a x ∧ a x ≤ w x.1 + b x := by
    have e : a x - b x = w x.1 - min (max x.2 0) (w x.1) := congrFun eq x
    have z : 0 ≤ w x.1 := nw x.1
    clear * - e z; grind
  exact ⟨(slight e l).2, exists_pair (H := ⟨H, m⟩) (hom S big) dom k.nonneg k.big (slight e l).1 b₀ ((half_pos (Grand.GradedComplexes.charge_pos b₀)).trans_le (slight e l).2)
    (fun x => mul_le_mul_of_nonneg_left (ab x).1 pN) fun x => (mul_le_mul_of_nonneg_left (ab x).2 pN).trans_eq (mul_add ..)⟩

end FormsAsCovers.Near.Line
