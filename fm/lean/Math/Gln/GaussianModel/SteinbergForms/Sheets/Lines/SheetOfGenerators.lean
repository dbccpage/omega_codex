import Gln.GaussianModel.SteinbergForms.Sheets.Lines.GenericSteps
import Gln.GaussianModel.SteinbergForms.Sheets.CircleGenericPoint
import Gln.GaussianModel.MaassForms.RichFields.LimitsOfTypes

noncomputable section
namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Lines

variable [SteinbergRankThree.Datum] {σ : Scale} {K L : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [World L] {𝒦 : Ultrafilter ℕ} {Θ : Integers.Theta L}
  {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {G ι : Type} [Finite ι] {φ : Z} {A : G → L.Sub Unit}

def Sheet.Generated {e : Maass.PPoint N.field K} (x : Sheet N e φ 𝒦) : Prop := ∃ (G : Type) (A : G → L.Sub Unit), (constants L).adjoin A = N.field ∧
  ∀ g, Realisable (fun j => e (N.act (φ ^ j) (A g))) ∧ ∀ (P : Power K 𝒦) (F : Fibre P), x.leg F (A g) = Lines.generic F fun j => e (N.act (φ ^ j) (A g))

namespace Lines

omit [SteinbergRankThree.Datum] in
theorem nearValues_adjoin {T : Type*} {l : Filter T} {E : T → Lin} [∀ t, Sited (E t)] {k F : SubField L} {x y : ∀ t, Maass.PPoint F (E t)} (gen : k.adjoin A = F)
    (h : BecomeGeneric l x) (c : ∀ t {ι : Type} [Finite ι] (X : L.Sub ι), k X → x t X = y t X) (a : ∀ g, NearValues l x (A g) (y · (A g))) {X : L.Sub ι} (m : F X) :
    NearValues l x X (y · X) := by
  subst gen
  have key {ι : Type} [Finite ι] {X : L.Sub ι} {Y} (n : NearValues l x X Y) (c : ∀ t, y t X ≤ Y t ∨ Y t ≤ y t X) : NearValues l x X (y · X) :=
    n.of_le (tendsto_iff_dist_tendsto_zero.1 n.tendsto_rk) fun t => by
      rw [← (y t).rk_eq n.mem, Real.dist_eq]
      obtain c | c := c t
      exacts [by rw [dist_comm, dist_of_le c]; exact le_abs_self _, by rw [abs_sub_comm, dist_of_le c]; exact le_abs_self _]
  refine SubField.adjoin_induction (p := fun X => NearValues l x X (y · X)) m (fun X k => ⟨SubField.adjoin_const k, by simp [c _ X k, tendsto_const_nhds]⟩)
    (fun p g => ⟨by simp, by simpa [(x _).map_perm p (a g).mem, (y _).map_perm p (a g).mem] using (a g).tendsto⟩)
    (fun _ _ m n a b => key (h.inf a b) fun t => .inl ((y t).inf_le m n)) (fun f _ m a => key (h.map a f) fun t => .inr ((y t).map_le f m))
    (fun f _ m a => key (h.comap a f) fun t => .inl ((y t).comap_le f m)) fun Y n a t => ⟨m, Metric.tendsto_nhds.2 fun ε p => ?_⟩
  obtain ⟨i, d⟩ := (Metric.tendsto_nhds.1 t (ε / 3) (by positivity)).exists
  filter_upwards [(a i).tendsto.eventually_lt_const (u := ε / 3) (by positivity)] with t b
  rw [Real.dist_0_eq_abs, abs_dist]
  linarith [dist_triangle4 (x t X) (x t (Y i)) (y t (Y i)) (y t X), (x t).dist_le m (n i), (y t).dist_le (n i) m, dist_comm X (Y i)]

theorem exists_leg {k E : SubField L} (gen : k.adjoin A = E) (e : ℕ → PartialFieldEmb E K) (c : ∀ j {ι : Type} [Finite ι] {X : L.Sub ι}, k X → e j X = e 0 X)
    (h : ∀ g, Realisable (e · (A g))) {P : Power K 𝒦} (F : Fibre P) : ∃ x : PartialFieldEmb E P.V.K, (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, k X → x X = P.diag (e 0 X)) ∧
      (∀ g, x (A g) = generic F (e · (A g))) ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι} (Y : K.Sub ι), E X → Tendsto (fun j => rk (Y ⊓ e j X)) atTop (𝓝 (rk (P.diag Y ⊓ x X))) := by
  subst gen
  have same : SameType (P.diag.compPartialFieldEmb ((e 0).restrict (k.le_adjoin A))) A fun g => generic F (e · (A g)) := .of_pi fun n p g C m =>
    tendsto_nhds_unique (tendsto_rk_generic F (h <| g ·) p (e 0 C)) (tendsto_const_nhds.congr fun j => by
      have a (i) : k.adjoin A (perm (p i) (A (g i))) := by simp
      have b := k.le_adjoin A m
      rw [← c j m, ← (e j).rk_eq ((k.adjoin A).inf ((k.adjoin A).pi a) b), (e j).map_inf ((k.adjoin A).pi a) b, (e j).map_pi a]
      simp only [(e j).map_perm _ (k.adjoin_self A _)])
  have type : TendsToType atTop (fun _ : ℕ => P.diag.invOn) (fun j g => e j (A g)) fun g => generic F (e · (A g)) := by
    rintro α _ p g _ ⟨C, -, rfl⟩
    have := Fintype.ofFinite α
    have k {L : Lin} [Ranked L] (X : α → L.Sub Unit) (C) : rk (.sigma X ⊓ C) = rk (.pi X ⊓ Lin.Sub.reindex (.sigmaEquivProd α Unit) C) := by
      rw [← rk_reindex (.sigmaEquivProd α Unit)]; congr 1; ext; simp
    simpa [k] using tendsto_rk_generic F (h <| g ·) p (C.reindex (.sigmaEquivProd α Unit))
  refine ⟨same.extend, same.extend_const, same.extend_gen, fun Y m => ?_⟩
  have const {ι : Type} [Finite ι] (Y : K.Sub ι) := Tracks.const (l := atTop) (j := fun _ : ℕ => P.diag.invOn) (B := fun j g => e j (A g))
    (A := fun g => generic F (e · (A g))) (P.diag.range_self Y)
  simp only [SitedFieldEmbedding.invOn_apply] at const
  refine type.tendsto_rk ((const Y).inf (SubField.adjoin_induction (p := fun X => Tracks _ _ _ _ (e · X) (same.extend X)) m (fun X m => ?_) (fun p g => ?_)
    (fun _ _ m n a b => ?_) (fun f _ m a => ?_) (fun f _ m a => ?_) fun Y n a t => .of_near fun ε p => ?_))
  · rw [same.extend_const m, funext (c · m)]; exact const _
  · simp only [PartialFieldEmb.map_perm _ p (k.adjoin_self A g), same.extend_gen]; exact (Tracks.gen g).copy p
  · simpa only [PHom.map_inf _ m n] using a.inf b
  · simpa only [PHom.map_map _ f m] using a.map f
  · simpa only [PHom.map_comap _ f m] using a.comap f
  obtain ⟨i, d⟩ := (Metric.tendsto_nhds.1 t ε p).exists
  exact ⟨_, _, a i, by rwa [PartialRankEmbedding.dist_eq _ m (n i), dist_comm], .of_forall fun _ => by rwa [PartialRankEmbedding.dist_eq _ m (n i), dist_comm]⟩

variable (𝒦) in
theorem exists_sheet {e : Maass.PPoint N.field K} (emb : ∃ f : PartialFieldEmb N.field K, ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → f X = e X)
    (gen : (constants L).adjoin A = N.field) (good : ∀ g, Good fun j => e (N.act (φ ^ j) (A g))) :
    ∃ x : Sheet N e φ 𝒦, ∀ g (P : Power K 𝒦) (F : Fibre P), x.leg F (A g) = generic F fun j => e (N.act (φ ^ j) (A g)) := by
  obtain ⟨f, emb⟩ := emb
  have mem (g) : N.field (A g) := gen ▸ SubField.adjoin_self _ A g
  obtain ⟨t, ht⟩ : ∃ t : ℕ → PartialFieldEmb N.field K, ∀ j {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → t j X = e (N.act (φ ^ j) X) :=
    ⟨fun j => f.comp (N.act (φ ^ j)) fun _ _ _ => N.act.mem _, fun _ _ _ _ m => emb _ _ (N.act.mem _ m)⟩
  have all : (constants L).adjoin (fun X : {X // N.field X ∧ Realisable fun j => e (N.act (φ ^ j) X)} => X.1) = N.field :=
    (SubField.adjoin_le.2 ⟨N.act.constants_le, (·.2.1)⟩).antisymm (gen.ge.trans (SubField.adjoin_comp_le (A := Subtype.val (p := fun X => N.field X ∧ Realisable fun j => e (N.act (φ ^ j) X)))
      fun g => ⟨_, mem g, (good g).real⟩))
  choose leg const value type using fun (P : Power K 𝒦) (F : Fibre P) => exists_leg all t
    (fun j _ _ _ n => by simp only [ht _ (N.act.constants_le n), N.act.const _ n]) (fun X => by simpa only [ht _ X.2.1] using X.2.2) F
  replace const (P F) {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : leg P F X = P.diag (e X) := by
    rw [const P F n, ht _ (N.act.constants_le n), N.act.const _ n]
  replace value (P F) {X} (m : N.field X) (r : Realisable fun j => e (N.act (φ ^ j) X)) : leg P F X = generic F fun j => e (N.act (φ ^ j) X) := by
    simpa only [ht _ m] using value P F ⟨X, m, r⟩
  have val (g P F) := value P F (mem g) (good g).real
  have transport {P P' F F' τ} (h : Fibre.IsTransport F F' τ) {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) :
      F.field (leg P F X) ∧ τ (leg P F X) = leg P' F' X := by
    have a ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (m : N.field X) : F.field (leg P F X) := ((leg P F).restrict gen.le).mem_of_adjoin
      (fun X n => show F.field (leg P F X) from const P F n ▸ SubField.sup_left (P.diag.range_self _))
      (fun g => show F.field (leg P F (A g)) from val g P F ▸ ((good g).real.transport h).1) (gen.ge m)
    exact ⟨a m, PartialFieldEmb.ext_adjoin ((τ.comp _ a).restrict gen.le) ((leg P' F').restrict gen.le)
      (fun X n => show τ (leg P F X) = leg P' F' X by rw [const _ _ n, const _ _ n, h.diag])
      (fun g => show τ (leg P F _) = leg P' F' _ by rw [val, val, ((good g).real.transport h).2]) (gen.ge m)⟩
  have smul {P} {F F' : Fibre P} {u : ℚ_[ℓ]} {n : ℕ} (z : u ≠ 0) (v : u.valuation = n) (h : F'.pt = u • F.pt) {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) :
      leg P F' X = leg P F (N.act (φ ^ n) X) :=
    PartialFieldEmb.ext_adjoin ((leg P F').restrict gen.le) (((leg P F).comp (N.act (φ ^ n)) fun _ _ _ => N.act.mem _).restrict gen.le)
      (fun X n => show leg P F' X = leg P F (N.act _ X) by rw [N.act.const _ n, const _ _ n, const _ _ n])
      (fun g => show leg P F' _ = leg P F (N.act _ _) by
        have := (good g).smul z v
        simp only [add_comm _ n, pow_add, N.act.mul_apply _ _ (mem g)] at this
        rw [val, this.2 h, value P F (N.act.mem _ (mem g)) this.1]) (gen.ge m)
  refine ⟨⟨leg _, fun F _ _ _ m => (F.exists_transport F).elim fun _ h => (transport h m).1, fun h m => (transport h m).2,
    fun F _ _ _ Y m => by simpa only [ht _ m] using type _ F Y m, fun {P F F' u _ _ X} h m => ?_, fun {_ _ X} m ε p => ?_, fun {_ _ X} Y m ε p => ?_⟩, val⟩
  · have z : u ≠ 0 := fun z => let ⟨r, p, s⟩ := F'.spread; by simpa [h, z, p.not_ge] using (s 0 0).exists
    obtain ⟨n, v | v⟩ := u.valuation.eq_nat_or_neg
    · rw [v, zpow_natCast, smul z v h m]
    · rw [smul (F := F') (F' := F) (n := n) (inv_ne_zero z) (by simp [v]) (by simp [h, z]) (N.act.mem _ m), ← N.act.mul_apply _ _ m]; simp [v, N.act.one_apply m]
  · let T := {t : (ℝ × ℝ) × Σ P : Power K 𝒦, Fibre P // t.2.2.OnCircle t.1.2 ∧ 0 < t.1.1 * t.1.2}
    let l := Filter.comap (fun t : T => t.1.1) ((𝓝[>] 0).curry atTop)
    let r (t : T) (x : PartialFieldEmb N.field t.1.2.1.V.K) := ((redMod (t.1.1.1 * t.1.1.2)).toPPoint ⊤).comp x.toPPoint fun _ _ _ _ => trivial
    have hr (t : T) (x y) {ι : Type} [Finite ι] (X Y : L.Sub ι) : exc (r t x X) (r t y Y) = excMod _ (x X) (y Y) := (excMod_eq_excess _ _ t.2.2).symm
    have deep : Tendsto (fun t : T => t.1.1.1 * t.1.1.2) l atTop :=
      (Tendsto.curry (f := fun c M : ℝ => c * M) (eventually_nhdsWithin_of_forall fun _ p => tendsto_id.const_mul_atTop p)).comp tendsto_comap
    have := nearValues_adjoin (l := l) (x := fun t => r t (t.1.2.1.diag.compPartialFieldEmb f)) (y := fun t => r t (leg _ t.1.2.2)) gen (fun ι _ X Y x y => ?_)
      (fun t _ _ X n => congrArg (redMod _ ·) (by simp [const _ _ n, emb _ _ (N.act.constants_le n)])) (fun g => ⟨mem g, ?_⟩) m
    · obtain ⟨c, h, c0⟩ := ((eventually_curry_iff.1 (eventually_comap.1 (this.tendsto.eventually_le_const p))).and self_mem_nhdsWithin).exists
      refine ⟨c, c0, (h.and (eventually_gt_atTop 0)).mono fun M ⟨h, M0⟩ P F o => ?_⟩
      rw [distMod_comm, distMod_eq_dist _ _ (mul_pos c0 M0), ← emb _ _ m]
      exact h ⟨⟨(c, M), P, F⟩, o, mul_pos c0 M0⟩ rfl
    · convert ((tendsto_excMod_atTop (f X) (f Y)).comp deep).const_sub (rk X) using 2 with t
      · have := (hr t (t.1.2.1.diag.compPartialFieldEmb f) (t.1.2.1.diag.compPartialFieldEmb f) X Y).trans ((t.1.2.1.V.isScalingEmbedding₂ one_pos).excMod_eq (f X) (f Y) t.2.2)
        rw [excess_eq_rank_sub_rank_inf₂, PSpec.rk_eq _ x, mul_one] at this
        rw [Function.comp, ← this, sub_sub_cancel]
      · rw [f.exc_apply_apply x y, excess_eq_rank_sub_rank_inf₂, sub_sub_cancel]
    refine Metric.tendsto_nhds.2 fun ε p => eventually_comap.2 (eventually_curry_iff.2 (((good g).near 𝒦 (ε / 3) (by positivity)).mono fun c h => h.mono ?_))
    rintro M h ⟨⟨_, P, F⟩, o⟩ rfl
    rw [Real.dist_0_eq_abs, abs_dist, dist_eq_two_mul_excess, PSpec.rk_eq _ (mem g), PSpec.rk_eq _ (mem g), hr, val, add_sub_cancel_right]
    have := h P F o.1
    rw [pow_zero, N.act.one_apply (mem g), ← emb _ _ (mem g)] at this
    exact (mul_le_mul_of_nonneg_left this two_pos.le).trans_lt (by linarith)
  obtain ⟨⟨P₀, F₀⟩⟩ | n := (isEmpty_or_nonempty (Σ P : Power K 𝒦, Fibre P)).symm
  swap; · exact ⟨1, one_pos, .of_forall fun _ P F => n.elim ⟨P, F⟩⟩
  have x := (F₀.exists_transport F₀).elim fun _ h => (transport h m).1
  have y : F₀.field (P₀.diag Y) := SubField.sup_left (P₀.diag.range_self Y)
  refine (F₀.exists_order x y p).imp fun C => .imp_right fun h => h.mono fun M h P F o => ?_
  obtain ⟨u, F', n, e, h⟩ := h P F o
  obtain ⟨τ, t⟩ := F₀.exists_transport F'
  have z : u ≠ 0 := by rintro rfl; simp at n
  have := h τ t
  rwa [← τ.exc_apply_apply x y, (transport t m).2, t.diag, smul (n := 0) z (by
    simpa [Padic.norm_eq_zpow_neg_valuation z, zpow_eq_one_iff_right₀ _ Bop.one_lt.ne'] using n) e m, pow_zero, N.act.one_apply m] at this

end Lines
end SteinbergForms.Sheets
