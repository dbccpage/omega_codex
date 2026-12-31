import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.LimitRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms
import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.Towers

noncomputable section
namespace FormsAsCovers.Summit.Model
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Finset Tests.Sec

section
variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) {L : Val E → ℝ}

def constants : Subring (Cen X) := (emb (UltraPower K late) X.Lim).toRingHom.range.comap (Cen X).subtype

theorem exists_constants [Algebra ℚ K] : ∃ t : ℝ → constants X, Pairwise fun x y => IsUnit (t x - t y) := by
  let f : (ℕ → ℚ) →+* X.Lim := (UltraPower.mk late : (ℕ → X.F) →+* X.Lim).comp ((algebraMap ℚ X.F).compLeft ℕ)
  have c q : f q ∈ Cen X := Subring.mem_center_iff.2 fun s => by
    obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
    exact (map_mul ..).symm.trans (.trans (congrArg _ (funext fun n => (Algebra.commutes (q n) (s n)).symm)) (map_mul ..))
  let g : (ℕ → ℚ) →+* constants X := (f.codRestrict _ c).codRestrict _ fun q => ⟨_, emb_mk fun n => algebraMap ℚ K (q n)⟩
  choose q _ _ t using fun x : ℝ => x.exists_seq_rat_strictMono_tendsto
  refine ⟨fun x => g (q x), fun x y n => .of_mul_eq_one (g (q x - q y)⁻¹) ?_⟩
  rw [← map_sub, ← map_mul, ← map_one g]
  refine Subtype.ext (Subtype.ext ((UltraPower.mk_eq_mk late).2 (tendsto_const_nhds.congr' ?_)))
  filter_upwards [Nat.hyperfilter_le_atTop (((t x).sub (t y)).eventually_ne (sub_ne_zero.2 n))] with i (h : _ ≠ _)
  simp [mul_inv_cancel₀ (show q x i - q y i ≠ 0 from mod_cast h), -map_mul]

theorem exists_plain_params [Algebra ℚ K] (l : IsPolytope L) {s : Finset E} (le : ∀ φ ∈ s, ∀ G : Val E, G φ ≤ L G) (ge : ∀ G : Val E, ∃ φ ∈ s, L G ≤ G φ) :
    ∃ x, IsParams X L x ∧ ∀ i, x i ∈ Submodule.span (constants X) (cenUnit X '' s) := by
  have : Countable E := have := X.finite; Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable {Q : Val E → ℝ // IsPolytope Q} := Function.Surjective.countable
    (f := fun s : {s : Finset E // s.Nonempty} => ⟨_, s.1, s.2, rfl⟩) fun ⟨_, s, h, e⟩ => ⟨⟨s, h⟩, Subtype.ext e.symm⟩
  let : LinearOrder s := .lift' _ s.equivFin.injective
  have mem {f} (m : f ∈ Submodule.span (constants X) (cenUnit X '' s)) : f.1 ∈ X.𝒜 L := Submodule.span_induction (p := fun f _ => f.1 ∈ X.𝒜 L)
    (by rintro _ ⟨φ, m, rfl⟩; exact X.unit_mem (le φ m)) (X.𝒜 L).zero_mem (fun _ _ _ _ => (X.𝒜 L).add_mem) (fun c _ _ h => zero_add L ▸ X.mul_mem (let ⟨a, e⟩ := c.2; Set.mem_of_eq_of_mem e.symm (X.const_mem a)) h) m
  obtain ⟨t, many⟩ := exists_constants X
  refine (exists_parameters (u := fun φ : s => cenUnit X φ) (V := .span _ (cenUnit X '' s)) (N := fun (Q : {Q // IsPolytope Q}) a => X.Γ (Q.1 + a • L)) many Rk
    (fun _ _ => le_of_Rk X) (fun _ _ => X.fg_Γ _) (fun _ _ => Rk_ne_top (X.fg_Γ _) _) (fun Q f m a v h => X.Γ_mono (le_of_eq (by module)) (mem m _ v h))
    (fun φ => Submodule.subset_span ⟨_, φ.2, rfl⟩) (fun Q a _ c m z => ?_) fun Q => fwdDiff_vol X Q.2 l).imp
    fun x h => ⟨⟨fun i => mem (h.1 i), fun q => h.2 ⟨_, q⟩⟩, h.1⟩
  have e (T : Finset s) : 0 + (Q.1 + a • L) + ∑ _ ∈ T, L = Q.1 + (a + #T) • L := by rw [sum_const]; module
  obtain ⟨b, k, rfl⟩ := (exactFrom X).koszul (cenUnit X) (fun φ P _ v m => X.map_Γ φ P ▸ Submodule.mem_map_of_mem m) (φ := fun φ : s => φ.1) (fun _ => l)
    (fun φ => le φ φ.2) (by simpa using ge) (Q.2.add (l.nsmul a)) (c := c) (fun T => e T ▸ m T) (funext z)
  exact ⟨b, fun T => X.Γ_mono (e T).le (k T), by simp⟩

theorem exists_params_mem [Algebra ℚ K] {K' : Type} [OpField K'] (X' : Variety K' E d) (J : X.Lim →+* X'.Lim) (unit : ∀ φ, J (X.unit φ) = X'.unit φ)
    (const : ∀ a : UltraPower K late, ∃ b : UltraPower K' late, J (emb _ _ a) = emb _ _ b) (l : IsPolytope L) : ∃ x, IsParams X L x ∧ ∀ i, J (x i).1 ∈ X'.𝒜 L := by
  obtain ⟨s, hs, e⟩ := id l
  have le φ (m : φ ∈ s) (G : Val E) : G φ ≤ L G := e ▸ le_sup' G m
  refine (exists_plain_params X l le fun G => (le_sup'_iff hs).1 (congrFun e G).le).imp fun x h => ⟨h.1, fun i => ?_⟩
  refine Submodule.span_induction (p := fun (f : Cen X) _ => J f.1 ∈ X'.𝒜 L) ?_ (by simp) (fun _ _ _ _ a b => by simpa using add_mem a b) (fun c f _ h => ?_) (h.2 i)
  · rintro _ ⟨φ, m, rfl⟩; exact Set.mem_of_eq_of_mem (unit φ) (X'.unit_mem (le φ m))
  · obtain ⟨a, e⟩ := c.2
    obtain ⟨b, q⟩ := const a
    exact Set.mem_of_eq_of_mem ((map_mul J c.1.1 f.1).trans (congrArg (· * _) ((congrArg J e.symm).trans q))) (X'.𝒜_mono (zero_add L).le (X'.mul_mem (X'.const_mem b) h))

def diag₃ : K →+* UltraPower (UltraPower (UltraPower K late) late) late := mk₃.comp (Pi.constRingHom ..)

theorem diag₃_apply (a : K) : diag₃ a = UltraPower.diag late (UltraPower.diag late (UltraPower.diag late a)) := rfl

theorem diag₃_central (a : Subring.center K) : diag₃ a.1 ∈ Subring.center _ :=
  Subring.mem_center_iff.2 (mk₃_surjective.forall.2 fun b => (Commute.map (funext fun q => Subring.mem_center_iff.1 a.2 (b q)) mk₃).eq)

theorem mk_diag₃ (a : ℕ → K) : UltraPower.mk late (diag₃ <| a ·) = mk₃ fun q => UltraPower.diag late (a q.1) := rfl

theorem diag₃_emb {F : Type} [OpField F] [Consts K F] (a : K) : diag₃ (emb K F a) = emb _ _ (diag₃ a) := (emb_mk₃ fun _ => a).symm

end

theorem exists_sum_of_koszul {A : Type} [Ring A] {d : ℕ} {N : ℕ → AddSubgroup A} {x : Fin (d + 1) → Subring.center A} {s} (m : s ∈ N (d + 1))
    (h : ∀ c : _ → A, (∀ T, c T ∈ N #T) → RamanujanBound.Koszul.d x c = 0 → ∃ b : _ → A, (∀ T, b T ∈ N #T) ∧ RamanujanBound.Koszul.d x b = c) :
    ∃ b : _ → A, (∀ i, b i ∈ N d) ∧ ∑ i, b i * x i = s := by
  obtain ⟨b, k, e⟩ := h (fun T => if T = univ then s else 0) (fun T => by split <;> simp [*]) (funext fun T => sum_eq_zero fun i _ => by
    simp [show T.erase i ≠ univ from fun e => notMem_erase i T (e ▸ mem_univ i)])
  refine ⟨fun i => RamanujanBound.Koszul.sign i univ • b (univ.erase i), fun i => zsmul_mem (by simpa using k (univ.erase i)) _, .trans ?_ ((congrFun e univ).trans (by simp))⟩
  exact sum_congr rfl fun i _ => (smul_mul_assoc ..).trans (congrArg _ (Subring.mem_center_iff.1 (x i).2 _))

namespace Over
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) (H : (convex P).Convex)

abbrev constantSectionMap : Y.all.Map Y.wide H H := ⟨.id _, Y.steady, steady_mem⟩

variable {Y} in
theorem fn_mem_wideSec {D s} : s ∈ Y.flat.all.sec D → Y.flat.fn s ∈ Y.wideSec D := by
  rintro (rfl | ⟨V, Q, q, l, m⟩)
  · simp
  exact .inr ⟨V, q.1, l, (mk₃_surjective _).imp fun _ e => ⟨e, nearby_flat q.1 ((Tests.Tower.mem_sec q).2 m) e⟩⟩

abbrev flatMap : Y.flat.all.Map Y.wide H H := ⟨.id _, Y.flat.fn, fn_mem_wideSec⟩

theorem isProper_constantSectionMap : (Y.constantSectionMap H).IsProper := ⟨fun x => (steadyCenter x).2, let ⟨x, h, m, _⟩ := Y.all.params H.2
  ⟨d + 1, x, m, fun s m => (exists_sum_of_koszul (N := fun j => Y.wideSec (0 + j • H.1)) (wideSec_mono (zero_add _).ge m)
    fun _ => koszul_wide h H.2 (zero_mem (convex P).Convex)).imp fun b h =>
      ⟨fun i => wideSec_mono (le_of_eq (by change _ = (d + 1) • H.1 - H.1; module)) (h.1 i), h.2⟩⟩⟩

theorem exists_isChart {n Q x} (q : IsPolytope Q) (h : IsParams (Y.variety n) Q x) :
    ∃ y, Y.all.IsChart (Q ∘ X.val n) y ∧ ∀ i, Y.fn (y i) = .diag late (x i).1 := by
  have (m : ℕ) : ∃ R y, IsPolytope R ∧ IsParams (Y.variety m) R y ∧ (n ≤ m → R ∘ X.val m = Q ∘ X.val n ∧ y = x) := by
    by_cases l : n ≤ m
    · obtain ⟨f, k, e⟩ := X.mono l
      have k : ((X.chart n).map Y.change).Maps ((X.chart m).map Y.change) id f := Chart.Maps.map (c := .id ..) k Y.change
      exact ⟨_, x, q.comp f, Cover.Model.Inclusion.isParams (X := Y.variety n) (X' := Y.variety m)
        ⟨.id _, f, fun _ => rfl, fun φ => congrArg (UltraPower.diag late) (k.x φ), k.mem⟩ q h fun _ => rfl, fun _ => ⟨funext fun p => congrArg Q (e p), rfl⟩⟩
    · obtain ⟨y, h, -⟩ := exists_params_sup (Y.variety m) .zero .zero
      exact ⟨_, y, .sup .zero .zero, h, fun h => (l h).elim⟩
  choose R y r k e using this
  have l := (eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop
  exact ⟨_, ⟨R, y, .of_eq r (l.mono fun m l => (e m l).1), k, rfl⟩, fun i => UltraPower.mk_congr late (l.mono fun m l => congr(($((e m l).2) i).1))⟩

theorem isProper_flat : (Y.flatMap H).IsProper := by
  refine ⟨fun x => Subring.mem_center_iff.2 ((UltraPower.mk_surjective late).forall.2 fun a => (Commute.map (Subring.mem_center_iff.1 x.2 a) Y.flat.fn).eq), d + 1, ?_⟩
  obtain ⟨Q, near⟩ := X.exists_near H.2
  choose x h mem using fun n => exists_params_mem (Y.variety n) (Y.flat.variety n) (diag₃ (K := UltraPower Y.F late)) (fun _ => diag₃_apply _)
    (fun a => ⟨_, diag₃_emb a⟩) (near.2 n)
  choose y chart e using fun n => Y.exists_isChart (near.2 n) (h n)
  refine ⟨fun i => ⟨fun n => diag₃ (x n i).1, Subring.mem_center_iff.2 fun s => funext fun n => Subring.mem_center_iff.1 (diag₃_central (x n i)) (s n)⟩,
    fun i => (Tests.Tower.mem_sec (T := Y.flat.tower) near).2 (.of_mem (mem · i)), fun s m => ?_⟩
  have big := X.isBig_first
  have lim (j : ℕ) ε (p : 0 < ε) := tendsto_stage.eventually ((Tests.Tower.near_nsmul (T := Y.tower) near j).3 ε p)
  have cv (j n : ℕ) : IsConvex (j • (Q n ∘ X.val n)) := X.isConvex ((near.2 n).nsmul j)
  obtain ⟨τ, b, δ, den, k, eq⟩ := ((mem_wideSec (nsmul_mem H.2 _)).1 m).exists_fraction big (nsmul_mem H.2 _) (fun q => cv (d + 1) q.1) (lim (d + 1))
  obtain ⟨w, p, inv⟩ := den.exists_inv big
  choose β o sum using fun q => exists_sum_of_koszul (N := fun j => Y.all.sec (δ.1 q • X.first + j • (Q q.1 ∘ X.val q.1))) (Y.sec_le (add_comm ..).le (k q))
    fun _ => koszul_of_isChart (chart q.1) (big.smul (δ.2.1 q)).convex
  refine ⟨fun i => Y.seq (β · i) * w, fun i => ?_, ?_⟩
  · refine wideSec_mono (le_of_eq (by change d • H.1 + 0 = (d + 1) • H.1 - H.1; module)) (mul_mem_wideSec ((mem_wideSec (nsmul_mem H.2 d)).2
      ⟨_, rfl, nearby_of_weak (nsmul_mem H.2 d) fun ε z => ?_⟩) p)
    obtain ⟨M, p, l⟩ := X.exists_le_weak big.convex
    filter_upwards [δ.2.2.eventually_le_const (div_pos (half_pos z) p), lim d _ (half_pos z)] with q a c
    refine ⟨_, Divisors.add_mem (big.smul (δ.2.1 q)).convex (cv d q.1), fun v => ?_, o q i⟩
    have := le_of_abs_le (c v)
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp, smul_eq_mul] at this ⊢
    linarith [mul_le_mul_of_nonneg_left (le_of_abs_le (l v)) (δ.2.1 q).le, mul_le_mul_of_nonneg_right ((le_div_iff₀ p).1 a) (X.weak_pos v).le]
  · have z i : Y.flat.fn (fun n => diag₃ (x n i).1) = Y.seq fun q => y q.1 i := by rw [seq_apply, mk_diag₃]; simp only [e]
    rw [← mul_one s, ← inv, ← mul_assoc, eq, ← show ∑ i, (β · i) * (fun q => (y q.1 i).1) = b from funext fun q => (Finset.sum_apply ..).trans (sum q), map_sum, sum_mul]
    refine sum_congr rfl fun i _ => (congrArg _ (z i)).trans ?_
    rw [map_mul, mul_assoc, mul_assoc, Subring.mem_center_iff.1 (seq_central fun q => (y q.1 i).2) w]

end Over
end FormsAsCovers.Summit.Model
