import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.InnerMatrices

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology MulOpposite Model Model.Over Matrix
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ

variable {F P α : Type} [OpField F] [Divisors P] [Fintype α] {d k l : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b : Deg H} {M M' : Y.Mod H} {v : ℝ × ℝ}

theorem exists_of_rk_le {Λ : Type} {G : Λ → Fin k → F} {G' : Λ → Fin l → F}
    (h : ∀ n (e : Fin n → Λ), Mx.rk (.of fun i j => Sum.elim (G (e j)) (G' (e j)) i) ≤ Mx.rk (.of fun i j => G (e j) i)) : ∃ Z : Matrix _ _ F, ∀ e, Z *ᵥ G e = G' e := by
  let Γ := Submodule.span Fᵐᵒᵖ (.range fun e => Sum.elim (G e) (G' e))
  let p := LinearMap.funLeft Fᵐᵒᵖ F (Sum.inl : Fin k → Fin k ⊕ Fin l)
  have zero : Γ ⊓ p.ker = ⊥ := bot_unique fun x ⟨m, z⟩ => by
    obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 m
    choose e eq using (g · |>.2)
    have k := mass_map p (Mx.lin (.of fun i j => Sum.elim (G (e j)) (G' (e j)) i)).range
    rw [show Submodule.map p _ = Mx.img (.of fun i j => G (e j) i) from (LinearMap.range_comp (Mx.lin (.of fun i j => Sum.elim (G (e j)) (G' (e j)) i)) p).symm] at k
    refine QuaternionForms.saturated_bot (((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm ((add_le_iff_nonpos_right _).1 (k.trans_le (h n e))) ENNReal.toReal_nonneg)).resolve_right (Rk_finite _ _))
      ⟨⟨(c · |>.unop), funext fun i => ?_⟩, z⟩
    simp only [← eq, Finset.sum_apply]; rfl
  have := Saturated.isLat_of_fg QuaternionForms.saturated_bot (Saturated.fg (Rk.closed_closure Γ))
  obtain ⟨g, e⟩ := Ends.exists_quasi (p ∘ₗ (Rk.closure Γ).subtype)
  obtain ⟨Z, z⟩ := Mx.exists_lin (LinearMap.funLeft Fᵐᵒᵖ F Sum.inr ∘ₗ (Rk.closure Γ).subtype ∘ₗ g)
  refine ⟨Z, fun x => (LinearMap.congr_fun z (G x)).symm.trans ?_⟩
  have m := Rk.le_closure Γ (Submodule.subset_span ⟨x, rfl⟩)
  have null : Rk (Rk.closure Γ ⊓ Rk.closure p.ker) ⊥ = 0 := by rw [← Rk.closure_inf, zero, Rk.closure_self]
  exact congrArg (· ∘ Sum.inr) (sub_eq_zero.1 (QuaternionForms.saturated_bot null ⟨sub_mem (g (G x)).2 m, Rk.le_closure _ (LinearMap.sub_mem_ker_iff.2 (e ⟨_, m⟩))⟩))

variable (L : Flat fun _ => M) (L' : Flat fun _ => M') (f : M ⟶ M')

theorem exists_across (f : I → M.obj a →ₗ[Y.Cᵐᵒᵖ] M'.obj b) : ∃ g : L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] L'.mod.obj b, ∀ x, g (L.lim a x) = L'.lim b fun q => f q (x q) := by
  obtain ⟨g, e⟩ : ∃ g : L.mod.obj a →+ L'.mod.obj b, ∀ x, g (L.lim a x) = L'.lim b fun q => f q (x q) :=
    ⟨_, (L.lim a).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv L.lim_surjective)
      ⟨(L'.lim b).comp (AddMonoidHom.pi fun q => (f q).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ q)), fun x z => L'.lim_eq_zero.2 <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (L.lim_eq_zero.1 z) (fun _ => bot_le) fun q => by
          simpa [Submodule.map_span] using Rk.map_le (f q) (Y.Cᵐᵒᵖ ∙ x q) ⊥⟩⟩
  refine ⟨⟨g, MulOpposite.forall.2 <| mk₃_surjective.forall.2 fun c => L.lim_surjective.forall.2 fun x => ?_⟩, e⟩
  change g _ = op (mk₃ c : Y.flat.C) • g _
  rw [← L.lim_smul, e, e, ← L'.lim_smul]; simp only [LinearMap.map_smul]

def across (a) := (exists_across L L' fun _ => (f.app a).hom).choose

theorem across_lim (x) : across L L' f a (L.lim a x) = L'.lim a (f.app a <| x ·) := (exists_across L L' fun _ => (f.app a).hom).choose_spec x

theorem across_act (big : X.IsBig H) (h : IsTaut M) {s} (m : s ∈ Y.wideSec ↑(b - a)) (w) : across L L' f b (Free.act L a b s w) = Free.act L' a b s (across L L' f a w) := by
  have := h.space
  obtain ⟨τ, den, β, fat, eq⟩ := exists_den big m
  obtain ⟨_, inv, one⟩ := den.exists_inv big
  have zero := den.fat.mem big .zero
  let g := (across L L' f b ∘ₗ Free.act L a b s - Free.act L' a b s ∘ₗ across L L' f a) ∘ₗ .proj (φ := fun _ : Unit => L.mod.obj a) ()
  have null := tendsto_nhds_unique_of_eventuallyEq ((Ends.plainLim L big h).tendsto_lower (a := fun _ : Unit => a) big h.thick zero inv one g) (tendsto_const_nhds (x := 0)) <|
    eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => by
      have low {b : Deg H} {s} (m : s ∈ Y.wideSec ↑(b - a)) : s ∈ Y.wideSec ↑(b - (a - θ • Tests.Space.polar H)) :=
        wideSec_mono (by rw [← sub_add]; exact le_add_of_nonneg_right (smul_nonneg z.le big.nonneg)) m
      have key {b : Deg H} {β} (fat : Y.NearSection₂ H ↑(b - a) β) (m : Y.seq β ∈ Y.wideSec ↑(b - a)) (v) :
          across L L' f b (Free.act L (a - θ • Tests.Space.polar H) b (Y.seq β) v) = Free.act L' _ b (Y.seq β) (across L L' f _ v) := by
        obtain ⟨⟨c, mem, same⟩, v, rfl⟩ := And.intro (Ends.Lim.exists_exact big fat z) (L.lim_surjective v)
        replace mem : ∀ q, c q ∈ Y.all.sec ↑(b - (a - θ • Tests.Space.polar H)) := by rw [← sub_add]; exact mem
        rw [same] at m ⊢; rw [across_lim, Free.act_lim L mem (low m), Free.act_lim L' mem (low m), across_lim]; simp only [map_mul_apply]
      have τ0 : Y.seq τ ∈ Y.wideSec ↑(a - a) := by rwa [sub_self]
      refine (congrArg ENNReal.toReal (Rk.eq_zero ?_)).trans ENNReal.toReal_zero
      rintro _ ⟨v, rfl⟩
      have e (v) : across L L' f b (Free.act L a b s (Free.act L (a - θ • Tests.Space.polar H) a (Y.seq τ) v)) = Free.act L' a b s (across L L' f a (Free.act L _ a (Y.seq τ) v)) := by
        rw [key (by rw [sub_self]; exact den.fat) τ0, Free.act_act L (low τ0) m, Free.act_act L' (low τ0) m, eq, key fat (eq ▸ den.mul_mem big m)]
      exact sub_eq_zero.2 (e (v ()))
  exact sub_eq_zero.1 (QuaternionForms.saturated_bot (((ENNReal.toReal_eq_zero_iff _).1 null).resolve_right (Rk_finite _ _)) (LinearMap.mem_range_self g fun _ => w))

variable [Consts Y.C F] {S : Exchange Y.C F} (T : NearSectionPair H S) {ξ : I → M.obj a}

namespace NearSectionPair

theorem IsGood.map (g : IsGood S ξ) (h : IsTaut M') : IsGood S (f.app a <| ξ ·) :=
  ⟨⟨fun q c => by rw [← map_mul_apply, g.odd q c, _root_.map_smul], fun q => by rw [← _root_.map_smul, g.small]⟩, g.big, h.steady a⟩

theorem π_across (g : IsGood S ξ) (h : IsTaut M') (t : IsTaut M) {x}
    (m : x ∈ S.O v) : T.π L' (f.app a <| ξ ·) (a + T.deg v) x = across L L' f _ (T.π L ξ _ x) := by
  obtain ⟨σ, z, n, e, y, graph, null, eq⟩ := sends (T := T) (L := L) g m
  obtain ⟨u, same, wide, -⟩ := n.exists (a + T.deg v)
  refine Sends.eq (g.map f h) ⟨σ, z, n, e, fun q => ((y q).1, f.app _ (y q).2), fun q => ?_, null, by rw [← across_act L L' f g.big t (same ▸ wide), ← eq, across_lim]⟩
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (LinearMap.prodMap (.id (M := Y.Fn)) (f.app (a + T.deg v)).hom) (graph q))
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s, Prod.ext rfl (map_mul_apply f _).symm⟩

variable {T}

def Carries (e : T.Letter M a) (e' : T.Letter M' a) : Prop := ∀ v, ∀ x ∈ S.O v, e'.ψ L' v x = PermutationTwist.map S.γ (across L L' f _) (e.ψ L v x)

variable {L L' f}

theorem IsGood.carries (g : IsGood S ξ) (t : IsTaut M) (h : IsTaut M') : Carries L L' f (T.plain g) (T.plain (g.map f h)) := fun v _ m =>
  ((T.plain _).val_ψ L' m).trans (.trans (by rw [π_plain, π_plain, T.π_across L L' f g h t (Exchange.Θ_mem m)]) (congrArg (across L L' f _) ((T.plain g).val_ψ L m).symm))

theorem IsPlain.exists_carries (t : IsTaut M) (h : IsTaut M') {e : T.Letter M a} : T.IsPlain e → ∃ e', Carries L L' f e e' := by rintro ⟨ξ, g, rfl⟩; exact ⟨_, g.carries t h⟩

theorem Carries.map {e : T.Letter M a} {e'} (h : Carries L L' f e e') {s} (k : T.IsFree a b s) : Carries L L' f (e.map (k.maps M)) (e'.map (k.maps M')) := fun v x m => by
  have comm (y) : (k.maps M').lim L' v (across L L' f _ y) = across L L' f _ ((k.maps M).lim L v y) := by
    obtain ⟨y, rfl⟩ := L.lim_surjective y
    rw [across_lim, Maps.lim_lim, Maps.lim_lim, across_lim]; exact congrArg _ (funext fun _ => (map_mul_apply f _).symm)
  rw [ψ_map L' _ _ m, ψ_map L _ _ m, h v x m]; exact comm _

theorem sum_carries {e : α → T.Letter M a} {e'} (h : ∀ i, Carries L L' f (e i) ((e' : α → _) i)) {x} (m : ∀ i, x i ∈ S.O v) :
    (T.letters L' a).sum e' v x = PermutationTwist.map S.γ (across L L' f _) ((T.letters L a).sum e v x) := by
  rw [Letters.sum_apply, Letters.sum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => h i v _ (m i)

variable [Serves Y.C F] {𝒪 : Order Y.C F} (A : T.Frame L 𝒪 a k) (B : T.Frame L' 𝒪 a l)

omit [Serves Y.C F] in
theorem sum_G {e : α → T.Letter M a} {s : T.Letter M a} (h : ∀ v, ∀ x ∈ S.O v, ∑ j, (e j).ψ L v x = s.ψ L v x) : ∑ j, A.G (e j) = A.G s := funext fun i => by
  have k := congrFun (A.coords.obeys (kills (e := (Option.elim · s e)) (z := (Option.elim · (-1) 1)) (Option.rec (.neg .one) fun _ => .one) fun v x m => by simp [h v x m])) i
  exact (Finset.sum_apply ..).trans (neg_add_eq_zero.1 (by simpa [mulVec, dotProduct, mx] using k)).symm

variable (f) in
structure IsMatrix (Z : Matrix (Fin l) (Fin k) (Up F)) : Prop where
  one : Z * A.one = Z
  out {e e'} : Carries L L' f e e' → Z *ᵥ A.G e = B.G e'

variable (f) in
theorem exists_isMatrix : ∃ Z, IsMatrix f A B Z := by
  let Λ := {p : T.Letter M a × T.Letter M' a // Carries L L' f p.1 p.2}
  let R : Letters Y.C F := ⟨(T.letters L a).M, Λ, (·.1.1.ψ L)⟩
  have obeys : R.Obeys S.toTwin fun p => Sum.elim (A.G p.1.1) (B.G p.1.2) := fun α _ e z h => funext <| Sum.rec (congrFun (A.coords.obeys (e := (e · |>.1.1)) h)) <| congrFun <|
    B.coords.obeys (e := (e · |>.1.2)) <| h.mono fun D h => ⟨h.1, fun v x m =>
      (sum_carries (e · |>.2) fun i => add_sub_cancel (D, D) v ▸ (h.1 i).mem m).trans ((congrArg _ (h.2 v x m)).trans (LinearMap.map_zero _))⟩
  obtain ⟨Z, e⟩ := exists_of_rk_le (G := fun p : Λ => A.G p.1.1) (G' := (B.G ·.1.2)) fun n e => le_of_forall_gt_imp_ge_of_dense fun r lt => by
    obtain ⟨t, le, p⟩ := ((A.coords.large (e · |>.1.1) lt).and (eventually_gt_atTop 0)).exists
    have k := ((S.le_Rk_image _ (t, t)).trans (obeys.Rk_image_le ⟨fun e => (T.isRow L a).relations (e · |>.1.1), (T.isRow L a).finite⟩ e _)).trans le
    rw [area_diag p.le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg ((Mx.rk_nonneg _).trans lt.le) (sq_nonneg t))] at k; exact le_of_mul_le_mul_right k (by positivity)
  exact ⟨Z * A.one, by rw [Matrix.mul_assoc, A.one_one], fun h => by rw [← mulVec_mulVec, A.fix]; exact e ⟨(_, _), h⟩⟩

namespace IsMatrix
variable {A B Z} (h : IsMatrix f A B Z) (t : IsTaut M) (t' : IsTaut M')
include h t t'

omit [Serves Y.C F] in
theorem exists_matrix_map_image_eq {e : α → T.Letter M a} (p : ∀ i, T.IsPlain (e i)) :
    ∃ e' : α → T.Letter M' a, Z * mx A.G e = mx B.G e' ∧ ∀ v, (T.letters L' a).image S.toTwin e' v = ((T.letters L a).image S.toTwin e v).map (PermutationTwist.map S.γ (across L L' f _)) := by
  choose e' k using fun i => (p i).exists_carries (L := L) (L' := L') (f := f) t t'
  exact ⟨e', Matrix.ext fun i j => congrFun (h.out (k j)) i, fun v => by
    rw [← Submodule.map_comp]
    exact SetLike.ext fun y => exists_congr fun x => and_congr_right fun m => Eq.congr_left (sum_carries (v := v) (x := x) k fun i => m i trivial)⟩

theorem tendsto (g : T.Generates L a) : Tendsto (fun n : ℕ => len (f.app (a + T.deg (n, n))).hom / n ^ 2) atTop (𝓝 (Mx.rk Z)) := by
  have := t.space; have := t'.space
  have rank (b) : Rk (PermutationTwist.map S.γ (across L L' f b)).range ⊥ = .ofReal (len (f.app b).hom) := by
    have k := Ends.Lim.Fills.Rk_eq (J := Ends.plainLim L' g.big t') (Z := (f.app b).hom.range) (Z' := (across L L' f b).range) ⟨Submodule.fg_range _, fun x =>
      ⟨by rintro ⟨y, rfl⟩; obtain ⟨y, rfl⟩ := L.lim_surjective y; exact ⟨_, fun _ => ⟨_, rfl⟩, (across_lim ..).symm⟩,
        by rintro ⟨_, m, rfl⟩; choose y e using m; exact ⟨_, (across_lim L L' f y).trans (congrArg _ (funext e))⟩⟩⟩
    rw [← mass_sub le_top, ← mass_sub le_top, show mass ⊤ = mass (⊤ : Submodule Y.Cᵐᵒᵖ (M'.obj b)) from tendsto_nhds_unique (L'.tendsto_dim b) tendsto_const_nhds, sub_right_inj] at k
    exact (PermutationTwist.Rk_sub S.γ (across L L' f b).range ⊥).trans ((ENNReal.ofReal_toReal (Rk_finite _ _)).symm.trans (congrArg _ k))
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨_, _, base, -, frac⟩ := A.narrow one_pos p
  obtain ⟨_, e, plain, small⟩ := g.exists_letters one_pos (half_pos p)
  obtain ⟨⟨x, i, j⟩, y, u, w⟩ := And.intro (h.exists_matrix_map_image_eq t t' fun i => (A.mem (base i)).1) (h.exists_matrix_map_image_eq t t' plain)
  replace frac := (frac.mul Z).rk_le
  rw [h.one, i] at frac
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (B.coords.large y ((u ▸ Mx.rk_mul_le_left Z _).trans_lt (lt_add_of_pos_right _ (half_pos p)))), eventually_gt_atTop 0] with n large z
  specialize small n (mod_cast z)
  have low := ((S.le_Rk_image _ (n, n)).trans (B.coords.obeys.Rk_image_le (T.isRow L' a) x _)).trans ((Rk.mono_left ((j _).trans_le LinearMap.map_le_range)).trans (rank _).le)
  rw [Rat.cast_natCast] at small
  have high := (rank _).ge.trans ((Rk.triangle _ _ _).trans (add_le_add ((Rk.mono (Submodule.map_top _).ge (w (n, n)).ge).trans ((Rk.map_le ..).trans small.le)) large))
  have := Mx.rk_nonneg Z
  rw [area_diag n.cast_nonneg] at low high
  rw [ENNReal.ofReal_le_ofReal_iff (show 0 ≤ len _ from ENNReal.toReal_nonneg), ← le_div_iff₀ (by positivity)] at low
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), ← add_mul, ← div_le_iff₀ (by positivity)] at high
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith only [low, high, frac]

theorem comm {k' l'} {U : T.Frame L 𝒪 b k'} {V : T.Frame L' 𝒪 b l'} {Z'} (h' : IsMatrix f U V Z') {s} (m : T.IsFree a b s) : Z' * mat A U (m.maps M) = mat B V (m.maps M') * Z := by
  rw [← mat_one, ← h.one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine A.ext fun e base => ((A.mem base).1.exists_carries (L := L) (L' := L') (f := f) t t').elim fun e' k => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, mat_G, h.out k, mat_G, h'.out (k.map m)]

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.IsMatrix
