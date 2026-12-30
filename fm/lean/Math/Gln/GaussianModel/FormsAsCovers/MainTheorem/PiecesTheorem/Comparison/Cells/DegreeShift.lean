import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.LocalMatrices

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology MulOpposite Model Model.Over Matrix
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ
variable {F P α : Type} [OpField F] [Divisors P] [Fintype α] {d k l : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b a' b' u : Deg H} {M M' : Y.Mod H} {v : ℝ × ℝ}

section
variable {K : Type} [OpField K] [Consts K F] {S : Twin K F} {B : Ground} {A A' : B.Tame tripleUltrafilter}

structure Link.Within (N : Link A S) (A' : B.Tame tripleUltrafilter) : Prop where
  const (c : Up K) : N.Φ (emb _ _ c) ∈ Set.range A'.ι
  sample {v : ℝ × ℝ} {z : Up F} : S.IsSample v z → N.Φ z ∈ Set.range A'.ι

abbrev Link.Within.link {N : Link A S} (h : N.Within A') : Link A' S := { N with const := h.const, sample m := ⟨(N.sample m).1, h.sample m⟩ }

theorem Link.within (N : Link A S) : N.Within A := ⟨N.const, (N.sample · |>.2)⟩

end

structure Shifted (M M' : Y.Mod H) (u : Deg H) where
  app (a b : Deg H) : M.obj a →ₗ[Y.Cᵐᵒᵖ] M'.obj b
  comm {a b a' b' : Deg H} : a + u = a' → b + u = b' → ∀ s v, app b b' (mul M a b s v) = mul M' a' b' s (app a a' v)

namespace Shifted
open NearSectionPair
variable (f : Shifted M M' u) (L : Flat fun _ => M) (L' : Flat fun _ => M')

def lim (a b) := (exists_across L L' fun _ => f.app a b).choose

theorem lim_lim (x) : f.lim L L' a b (L.lim a x) = L'.lim b (f.app a b <| x ·) := (exists_across L L' fun _ => f.app a b).choose_spec x

theorem lim_act (big : X.IsBig H) (h : IsTaut M) (ea : a + u = a') (eb : b + u = b') {s} (m : s ∈ Y.wideSec ↑(b - a)) (w) :
    f.lim L L' b b' (Free.act L a b s w) = Free.act L' a' b' s (f.lim L L' a a' w) := by
  subst ea eb
  have := h.space
  obtain ⟨τ, den, β, fat, eq⟩ := exists_den big m
  obtain ⟨_, inv, one⟩ := den.exists_inv big
  have zero := den.fat.mem big .zero
  let g := (f.lim L L' b (b + u) ∘ₗ Free.act L a b s - Free.act L' (a + u) (b + u) s ∘ₗ f.lim L L' a _) ∘ₗ .proj (φ := fun _ : Unit => L.mod.obj a) ()
  have null := tendsto_nhds_unique_of_eventuallyEq ((Ends.plainLim L big h).tendsto_lower (a := fun _ : Unit => a) big h.thick zero inv one g) (tendsto_const_nhds (x := 0)) <|
    eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => by
      have low {b : Deg H} {s} (m : s ∈ Y.wideSec ↑(b - a)) : s ∈ Y.wideSec ↑(b - (a - θ • Tests.Space.polar H)) :=
        wideSec_mono (by rw [← sub_add]; exact le_add_of_nonneg_right (smul_nonneg z.le big.nonneg)) m
      have key {b : Deg H} {β} (fat : Y.NearSection₂ H ↑(b - a) β) (m : Y.seq β ∈ Y.wideSec ↑(b - a)) (v) : f.lim L L' b (b + u) (Free.act L (a - θ • Tests.Space.polar H) b (Y.seq β) v) =
          Free.act L' (a - θ • Tests.Space.polar H + u) _ (Y.seq β) (f.lim L L' _ _ v) := by
        obtain ⟨⟨c, mem, same⟩, v, rfl⟩ := And.intro (Ends.Lim.exists_exact big fat z) (L.lim_surjective v)
        replace mem : ∀ q, c q ∈ Y.all.sec ↑(b - (a - θ • Tests.Space.polar H)) := by rw [← sub_add]; exact mem
        rw [same] at m ⊢
        rw [lim_lim, Free.act_lim L mem (low m), Free.act_lim L' (by rwa [add_sub_add_right_eq_sub]) (by rw [add_sub_add_right_eq_sub]; exact low m), lim_lim]
        exact congrArg _ (funext fun _ => f.comm rfl rfl ..)
      have τ0 : Y.seq τ ∈ Y.wideSec ↑(a - a) := by rwa [sub_self]
      refine (congrArg ENNReal.toReal (Rk.eq_zero ?_)).trans ENNReal.toReal_zero
      rintro _ ⟨v, rfl⟩
      have e (v) : f.lim L L' b (b + u) (Free.act L a b s (Free.act L (a - θ • Tests.Space.polar H) a (Y.seq τ) v)) =
          Free.act L' (a + u) _ s (f.lim L L' a _ (Free.act L _ a (Y.seq τ) v)) := by
        rw [key (by rw [sub_self]; exact den.fat) τ0, Free.act_act L (low τ0) m,
          Free.act_act L' (by rw [add_sub_add_right_eq_sub]; exact low τ0) (by rwa [add_sub_add_right_eq_sub]), eq, key fat (eq ▸ den.mul_mem big m)]
      exact sub_eq_zero.2 (e (v ()))
  exact sub_eq_zero.1 (QuaternionForms.saturated_bot (((ENNReal.toReal_eq_zero_iff _).1 null).resolve_right (Rk_finite _ _)) (LinearMap.mem_range_self g fun _ => w))

variable [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {ξ : I → M.obj a}

theorem twist (e : a + u = a') (b : Deg H) : a + b + u = a' + b := e ▸ add_right_comm ..

def Carries (e : T.Letter M a) (e' : T.Letter M' a') : Prop := ∀ v, ∀ x ∈ S.O v, e'.ψ L' v x = PermutationTwist.map S.γ (f.lim L L' _ _) (e.ψ L v x)

theorem exists_plain (eq : a + u = a') (t : IsTaut M) (h : IsTaut M') {e : T.Letter M a} : T.IsPlain e → ∃ e' : T.Letter M' a', T.IsPlain e' ∧ f.Carries L L' e e' := by
  rintro ⟨ξ, g, rfl⟩
  have g' : IsGood S (f.app a a' <| ξ ·) := ⟨⟨fun q c => (f.comm eq eq ..).symm.trans (by rw [g.odd q c, _root_.map_smul]), fun q => by rw [← _root_.map_smul, g.small]⟩, g.big, h.steady a'⟩
  have key {v x} (m : x ∈ S.O v) : T.π L' (f.app a a' <| ξ ·) (a' + T.deg v) x = f.lim L L' _ _ (T.π L ξ (a + T.deg v) x) := by
    obtain ⟨σ, z, n, e, y, graph, null, k⟩ := sends (T := T) (L := L) g m
    obtain ⟨_, same, wide, -⟩ := n.exists (a + T.deg v)
    refine Sends.eq g' ⟨σ, z, n, e, fun q => ((y q).1, f.app _ _ (y q).2), fun q => ?_, null, by rw [← f.lim_act L L' g.big t (twist eq _) (twist eq _) (same ▸ wide), ← k, lim_lim]⟩
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (LinearMap.prodMap (.id (M := Y.Fn)) (f.app _ _)) (graph q))
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨⟨s.1, by subst eq; simpa using s.2⟩, Prod.ext rfl (f.comm eq (twist eq _) ..).symm⟩
  exact ⟨_, ⟨_, g', rfl⟩, fun v _ m => ((T.plain _).val_ψ L' m).trans (.trans (by rw [π_plain, π_plain, key (Exchange.Θ_mem m)]) (congrArg (f.lim L L' _ _) ((T.plain g).val_ψ L m).symm))⟩

theorem exists_carries (eq : a + u = a') (t : IsTaut M) (h : IsTaut M') {e : T.Letter M a} (p : T.IsPlain e) : ∃ e' : T.Letter M' a', f.Carries L L' e e' :=
  (f.exists_plain L L' eq t h p).imp fun _ => And.right

variable {L L' f}

theorem Carries.map {e : T.Letter M a} {e' : T.Letter M' a'} (h : f.Carries L L' e e') (ea : a + u = a') (eb : b + u = b') {s} (k : T.IsFree a b s) (k' : T.IsFree a' b' s) :
    f.Carries L L' (e.map (k.maps M)) (e'.map (k'.maps M')) := fun v x m => by
  have comm (y) : (k'.maps M').lim L' v (f.lim L L' _ _ y) = f.lim L L' _ _ ((k.maps M).lim L v y) := by
    obtain ⟨y, rfl⟩ := L.lim_surjective y
    rw [lim_lim, Maps.lim_lim, Maps.lim_lim, lim_lim]; exact congrArg _ (funext fun _ => (f.comm (twist ea _) (twist eb _) ..).symm)
  rw [ψ_map L' _ _ m, ψ_map L _ _ m, h v x m]; exact comm _

theorem sum_carries {e : α → T.Letter M a} {e' : α → T.Letter M' a'} (h : ∀ i, f.Carries L L' (e i) (e' i)) {x} (m : ∀ i, x i ∈ S.O v) :
    (T.letters L' a').sum e' v x = PermutationTwist.map S.γ (f.lim L L' _ _) ((T.letters L a).sum e v x) := by
  rw [Letters.sum_apply, Letters.sum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => h i v _ (m i)

variable [Serves Y.C F]

section
variable {𝒪 : Order Y.C F} (f) (A : T.Frame L 𝒪 a k) (B : T.Frame L' 𝒪 a' l)

structure IsMatrix (Z : Matrix (Fin l) (Fin k) (Up F)) : Prop where
  one : Z * A.one = Z
  out {e e'} : f.Carries L L' e e' → Z *ᵥ A.G e = B.G e'

theorem exists_isMatrix : ∃ Z, f.IsMatrix A B Z := by
  let Λ := {p : T.Letter M a × T.Letter M' a' // f.Carries L L' p.1 p.2}
  let R : Letters Y.C F := ⟨(T.letters L a).M, Λ, (·.1.1.ψ L)⟩
  have obeys : R.Obeys S.toTwin fun p => Sum.elim (A.G p.1.1) (B.G p.1.2) := fun α _ e z h => funext <| Sum.rec (congrFun (A.coords.obeys (e := (e · |>.1.1)) h)) <| congrFun <|
    B.coords.obeys (e := (e · |>.1.2)) <| h.mono fun D h => ⟨h.1, fun v x m =>
      (sum_carries (e · |>.2) fun i => add_sub_cancel (D, D) v ▸ (h.1 i).mem m).trans ((congrArg _ (h.2 v x m)).trans (LinearMap.map_zero _))⟩
  obtain ⟨Z, e⟩ := exists_of_rk_le (G := fun p : Λ => A.G p.1.1) (G' := (B.G ·.1.2)) fun n e => le_of_forall_gt_imp_ge_of_dense fun r lt => by
    obtain ⟨t, le, p⟩ := ((A.coords.large (e · |>.1.1) lt).and (eventually_gt_atTop 0)).exists
    have k := ((S.le_Rk_image _ (t, t)).trans (obeys.Rk_image_le ⟨fun e => (T.isRow L a).relations (e · |>.1.1), (T.isRow L a).finite⟩ e _)).trans le
    rw [area_diag p.le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg ((Mx.rk_nonneg _).trans lt.le) (sq_nonneg t))] at k; exact le_of_mul_le_mul_right k (by positivity)
  exact ⟨Z * A.one, by rw [Matrix.mul_assoc, A.one_one], fun h => by rw [← mulVec_mulVec, A.fix]; exact e ⟨(_, _), h⟩⟩

variable {f A B Z} (h : f.IsMatrix A B Z) (eq : a + u = a') (t : IsTaut M) (t' : IsTaut M')
include h eq t t'

omit [Serves Y.C F] in
theorem IsMatrix.exists_mul_matrix_eq_of_isPlain {e : α → T.Letter M a} (p : ∀ i, T.IsPlain (e i)) : ∃ e' : α → T.Letter M' a', Z * mx A.G e = mx B.G e' := by
  choose e' k using fun i => f.exists_carries L L' eq t t' (p i)
  exact ⟨e', Matrix.ext fun i j => congrFun (h.out (k j)) i⟩

theorem IsMatrix.comm {k' l'} {U : T.Frame L 𝒪 b k'} {V : T.Frame L' 𝒪 b' l'} {Z'} (h' : f.IsMatrix U V Z') (eb : b + u = b') {s} (m : T.IsFree a b s) (m' : T.IsFree a' b' s) :
    Z' * mat A U (m.maps M) = mat B V (m'.maps M') * Z := by
  rw [← mat_one, ← h.one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine A.ext fun e base => (f.exists_carries L L' eq t t' (A.mem base).1).elim fun e' k => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, mat_G, h.out k, mat_G, h'.out (k.map eq eb m m')]

end

namespace IsMatrix
set_option backward.isDefEq.respectTransparency false
variable {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {U : T.Sited L N.order a k} {V : T.Sited L' N.order a' l} {Z : Matrix (Fin l) (Fin k) (Up F)} (h : f.IsMatrix U.1 V.1 Z)
  (eq : a + u = a') (t : IsTaut M) (t' : IsTaut M')
include h eq t t'

theorem one_mul : V.one * Z = Z := by
  rw [← h.one, ← Matrix.mul_assoc]
  exact U.1.ext fun e m => (f.exists_carries L L' eq t t' (U.mem m).1).elim fun _ k => by rw [← Matrix.mulVec_mulVec, h.out k, V.fix]

theorem isLocal : N.Local Z := Link.local_of fun _ p => by
  obtain ⟨_, _, base, -, k⟩ := U.narrow p (Rat.cast_pos.2 p)
  obtain ⟨_, e⟩ := h.exists_mul_matrix_eq_of_isPlain eq t t' fun i => (U.mem (base i)).1
  replace k := k.mul Z
  rw [h.one, e] at k; exact ⟨_, _, Link.local_G V.1 _, k⟩

theorem tame {A' : B.Tame tripleUltrafilter} (within : N.Within A') (g : T.Generates L a) (g' : T.Generates L' a') : ∀ i j, N.Φ (Z i j) ∈ Set.range A'.ι := Link.Near.tame (N := within.link) fun ε p => by
  obtain ⟨ρ, z, lt⟩ := exists_rat_btwn (div_pos p three_pos)
  obtain ⟨n, pos, x, y⟩ := ((eventually_gt_atTop 0).and (((g.tendsto_dim U.1).eventually_lt_const (lt_add_of_pos_left _ z)).and
    ((g'.tendsto_dim V.1).eventually_lt_const (lt_add_of_pos_left _ z)))).exists
  rw [div_lt_iff₀ (by positivity), ← area_diag n.cast_nonneg, ← Rat.cast_natCast] at x y
  obtain ⟨_, _, _, w, base, c, -, first, -⟩ := U.low ((T.Rk_letters L ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dim_nonneg).2 x))
  obtain ⟨_, _, _, _, -, c', low, -, last⟩ := V.low ((T.Rk_letters L' ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dim_nonneg).2 y))
  obtain ⟨_, e⟩ := h.exists_mul_matrix_eq_of_isPlain eq t t' fun i => (U.mem (base i)).1
  replace first := first.mul Z
  rw [h.one, ← Matrix.mul_assoc, e] at first
  obtain ⟨W, e⟩ := Link.exists_tame (N := within.link) (x := V.one) fun _ _ => within.const _
  exact (((Link.Near.frac (N := within.link) (ε := 0) ⟨W, by rw [e, sub_self, Mx.rk_zero]⟩ last).frac
    (V.coords.obeys.frac_frame (T.isRow L' a') (c · · |>.poly) _ (c' · · |>.poly) low)).frac first).imp fun _ l => by linarith

theorem fixed {g : 𝔖} (fix : ∀ t ∈ T.reserved, g t = t) (i j) : g • Z i j = Z i j := by
  obtain ⟨θ, u, o, e⟩ := exists_swap (Up Y.C) T.off_free fix (Set.countable_singleton (Z i j))
  obtain ⟨_, free, val⟩ := exists_const (T := T) o
  have k := h.comm eq t t' h eq (free a) (free a')
  rw [← sec_eq U U, ← sec_eq V V, sec_const _ (free a) val, sec_const _ (free a') val, Matrix.smul_mul, h.one_mul eq t t',
    show emb (Up Y.C) (Up F) θ • U.one = U.one * .diagonal fun _ => emb (Up Y.C) (Up F) θ from
      Matrix.ext fun i j => by rw [Matrix.mul_diagonal]; exact commute_off (K := Up Y.C) o ((emb _ (Up F)).lies_iff.2 (U.lies_P i j)), ← Matrix.mul_assoc, h.one] at k
  exact (u.map (emb (Up Y.C) (Up F))).mul_left_injective ((e _ rfl).symm.trans ((congrFun₂ k i j).symm.trans (Matrix.mul_diagonal ..)))

end FormsAsCovers.Summit.Prime.Yoneda.Shifted.IsMatrix
