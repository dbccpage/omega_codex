import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.InnerMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SiteGrouping
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SheafHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ScalarReduction

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over CategoryTheory
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ

variable {K F : Type} [OpField K] [OpField F] {B : Ground} {A : B.Tame tripleUltrafilter}

theorem exists_factor {R E : Type} [OpField R] [OpField E] (ι : R →ₒ E) (φ : K →+* E) (h : ∀ x, φ x ∈ Set.range ι) (smul : ∀ (g : 𝔖) x, φ (g • x) = g • φ x) : ∃ κ : K →ₒ R, ∀ x, ι (κ x) = φ x := by
  choose κ e using h
  refine ⟨⟨.mk' ⟨⟨κ, ?_⟩, fun _ _ => ?_⟩ fun _ _ => ?_, fun _ _ => ?_, norm_hom _⟩, e⟩ <;> apply ι.injective <;> simp [RingHom.mk', e, smul]

theorem move_trans (J J' : Site ↪ Site) (x : K) : QuaternionForms.move J' (QuaternionForms.move J x) = QuaternionForms.move (J.trans J') x := by
  obtain ⟨U, c, o⟩ := exists_lies x
  obtain ⟨⟨g, a⟩, h, b⟩ := And.intro (Site.exists_extend c J.injective.injOn) (Site.exists_extend (c.image J) J'.injective.injOn)
  rw [QuaternionForms.move_eq _ (lies_move J o) b, QuaternionForms.move_eq _ o a, QuaternionForms.move_eq (g := h * g) _ o fun t m => (congrArg h (a t m)).trans (b _ ⟨t, m, rfl⟩), mul_smul]

theorem limHom_move (φ : K →+* B.E) (J x) : limHom φ (QuaternionForms.move J x) = limHom (φ.comp (moveHom J)) x := by
  obtain ⟨x, rfl⟩ := mk₃_surjective x
  obtain ⟨U, c, o⟩ := exists_lies x
  obtain ⟨g, e⟩ := Site.exists_extend c J.injective.injOn
  rw [QuaternionForms.move_eq _ (lies_mk₃ o.apply) e, smul_mk₃, limHom_mk, limHom_mk]
  exact congrArg _ (funext fun q => congrArg φ (QuaternionForms.move_eq _ (o.apply q) e).symm)

theorem limHom_emb [Consts K F] (φ : F →+* B.E) (x : Up K) : limHom φ (emb _ _ x) = limHom (φ.comp (emb K F).toRingHom) x := by
  rw [← mk_rep x, emb_mk₃, limHom_mk, limHom_mk]; rfl

def placed (ψ : Bunch F →ₒ B.E) (J : Site ↪ Site) : F →+* B.E := ψ.toRingHom.comp (Bunch.of.toRingHom.comp (moveHom J))

variable (A) in
structure Host [Consts K F] (S : Twin K F) where
  ψ : Bunch F →ₒ B.E
  consts : B.consts = (ψ.comp (emb (Bunch K) _)).toRingHom.range
  splits : B.SplitsAt tripleUltrafilter
  bezout (x : B.E) : ∃ c ∈ B.consts, ∃ u ∈ B.ring, ‖c‖ ≤ ‖x‖ ∧ x * c * u = x
  tame {u : I → B.E} : (∀ q, u q ∈ B.consts) → UltraPower.mk tripleUltrafilter u ∈ Set.range A.ι
  group : Subgroup B.G
  fixed (x : Bunch F) : ∀ g ∈ group, B.act g (ψ x) = ψ x
  sample (J : Site ↪ Site) {v : ℝ × ℝ} {z : Up F} : S.IsSample v z → z ∈ IsBezout.ring (placed ψ J) ∧ limHom (placed ψ J) z ∈ Set.range A.ι
  narrow (J : Site ↪ Site) : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z, S.IsSample (t, t) z →
    ∃ a : B.seqs I, limHom (placed ψ J) z = UltraPower.mk tripleUltrafilter a.1 ∧ ∀ m, ‖z‖ ≤ B.rank tripleUltrafilter m a + ε

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {S : Exchange Y.C F} (T : NearSectionPair H S)

variable (B) in
def spectators : {site : Site ↪ Site // Set.range site = B.rowsᶜ} := Classical.indefiniteDescription _ <|
  (exists_avoid (B.countable.mono Set.subset_union_left)).elim fun J far => exists_range J far.subset_compl_right

variable (B) in
structure Placing where
  (J site : Site ↪ Site)
  range_site : Set.range site = B.rowsᶜ
  free (t : Site) : J (T.free t) = head (site t)
  rest : ∀ t ∈ T.reserved, bunch (J t) ∈ B.rows
  onto : bunch ⁻¹' B.rowsᶜ ⊆ .range J
  (own few : Set Site)
  room : own ⊆ B.rows ∧ (B.rows \ own).Infinite
  infinite : few.Infinite ∧ few ⊆ T.reserved
  heads : J '' few ⊆ head '' own
  site_eq : site = spectators B

variable {T} in
theorem Placing.exists_onto (p : Placing B T) {extra : Site ↪ Site} (off : Disjoint (.range extra) (T.reserved ∪ .range T.free)) : Nonempty {p : Placing B T // Function.Surjective p.J} := by
  have big {S : Set Site} (e : Site ↪ Site) (m : ∀ t, e t ∈ S) : Cardinal.mk S = .mk Site := (Cardinal.mk_set_le _).antisymm ⟨e.codRestrict S m⟩
  obtain ⟨g, e⟩ := Cardinal.extend_function (s := T.reserved ∪ .range T.free) ((Function.Embedding.subtype _).trans p.J) <| Cardinal.eq.1 <|
    (big extra fun t => by exact off.notMem_of_mem_left ⟨t, rfl⟩).trans (big (extra.trans p.J) (by rintro t ⟨s, k⟩; exact off.notMem_of_mem_left ⟨t, (p.J.injective k).symm⟩ s.2)).symm
  exact ⟨{ p with
    J := g, free t := (e ⟨_, .inr ⟨t, rfl⟩⟩).trans (p.free t), rest t m := Set.mem_of_eq_of_mem (congrArg bunch (e ⟨t, .inl m⟩)) (p.rest t m), onto t _ := g.surjective t
    heads := (Set.image_congr fun t m => e ⟨t, .inl (p.infinite.2 m)⟩).trans_subset p.heads }, g.surjective⟩

theorem nonempty_placing {extra : Site ↪ Site} (off : Disjoint (.range extra) (T.reserved ∪ .range T.free)) (inf : B.rows.Infinite) : Nonempty (Placing B T) := by
  obtain ⟨site, range, usual⟩ : ∃ site : Site ↪ Site, Set.range site = B.rowsᶜ ∧ site = spectators B := ⟨_, (spectators B).2, rfl⟩
  obtain ⟨ρ, mem⟩ : ∃ ρ : Bool × ℕ ↪ Site, ∀ x, ρ x ∈ B.rows := ⟨((Encodable.encode' _).trans inf.natEmbedding).trans (.subtype _), fun _ => Subtype.prop _⟩
  let ζ := (Infinite.natEmbedding Site).trans T.spare
  have res (n) : ζ n ∈ T.reserved := .inr ⟨_, rfl⟩
  have ne (t x) : site t ≠ ρ x := fun e => range.le ⟨t, e⟩ (mem x)
  obtain ⟨w, inj, free, far⟩ : ∃ w : Site × Site → Site, w.Injective ∧ (∀ t, w (t, Classical.arbitrary _) = T.free t) ∧ ∀ x, w x ∉ T.reserved := by
    classical
    refine ⟨fun x => if x.2 = Classical.arbitrary _ then T.free x.1 else extra (pair x), fun x y e => ?_, by simp, fun x => ?_⟩
    · dsimp only at e; split_ifs at e with a b b
      exacts [Prod.ext (T.free.injective e) (a.trans b.symm), (off.ne_of_mem ⟨_, rfl⟩ (.inr ⟨_, rfl⟩) e.symm).elim, (off.ne_of_mem ⟨_, rfl⟩ (.inr ⟨_, rfl⟩) e).elim, by simpa using e]
    dsimp only; split_ifs; exacts [T.off_free.notMem_of_mem_left ⟨_, rfl⟩, (off.notMem_of_mem_left ⟨_, rfl⟩ <| .inl ·)]
  let F := Sum.elim (Prod.map site id) fun n => (ρ (true, n), Classical.arbitrary Site)
  have e := inj.sumElim ζ.injective fun x n e => far x (e ▸ res n)
  have f : F.Injective := (site.injective.prodMap Function.injective_id).sumElim (fun _ _ => by simp) fun _ _ e => ne _ _ (congrArg (·.1) e)
  have other (x) : (F x).1 ≠ ρ (false, 0) := by cases x <;> simp [F, ne]
  obtain ⟨j, val, out⟩ : ∃ j : Site → Site, (∀ x, j (Sum.elim w ζ x) = pair (F x)) ∧ ∀ t, (¬∃ x, Sum.elim w ζ x = t) → j t = within (ρ (false, 0)) t :=
    ⟨_, e.extend_apply _ _, Function.extend_apply' _ _⟩
  have cases (t) : (∃ x, Sum.elim w ζ x = t) ∨ j t = within (ρ (false, 0)) t := or_iff_not_imp_left.2 (out t)
  refine ⟨⟨j, fun s t h => ?_⟩, site, range, fun t => (congrArg j (free t)).symm.trans (val (.inl _)), fun t n => ?_, pair.surjective.forall.2 fun (t, u) m => ?_, .range (ρ ∘ Prod.mk true), .range ζ,
    ⟨Set.range_subset_iff.2 fun _ => mem _, Set.infinite_of_injective_forall_mem (ρ.injective.comp (Prod.mk_right_injective false)) fun _ => ⟨mem _, by simp⟩⟩,
    ⟨Set.infinite_range_of_injective ζ.injective, Set.range_subset_iff.2 res⟩, by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨_, ⟨n, rfl⟩, (val (.inr n)).symm⟩, usual⟩
  · obtain ⟨⟨x, rfl⟩ | a, ⟨y, rfl⟩ | b⟩ := And.intro (cases s) (cases t)
    exacts [congrArg _ (f (pair.injective (by rwa [val, val] at h))), (other x (congrArg (·.1) (pair.injective ((val x).symm.trans (h.trans b))))).elim,
      (other y (congrArg (·.1) (pair.injective ((val y).symm.trans (h.symm.trans a))))).elim, (within _).injective (a.symm.trans (h.trans b))]
  · obtain ⟨x | x, rfl⟩ | a := cases t
    exacts [(far x n).elim, Set.mem_of_eq_of_mem ((congrArg bunch (val _)).trans (bunch_pair ..)) (mem (true, x)), Set.mem_of_eq_of_mem ((congrArg bunch a).trans (bunch_pair ..)) (mem _)]
  obtain ⟨t, rfl⟩ := range.ge (show t ∈ B.rowsᶜ by simpa using m)
  exact ⟨_, val (.inl (t, u))⟩

namespace Host
variable {T} (h : Host A S.toTwin) (p : Placing B T)

abbrev j : Y.C →ₒ B.E := (h.ψ.comp (emb (Bunch Y.C) _)).comp Bunch.incl

theorem placed_emb (J) (c : Y.C) : placed h.ψ J (emb _ F c) = h.ψ (emb (Bunch Y.C) _ (Bunch.of (QuaternionForms.move J c))) := congrArg h.ψ (map_move J (emb Y.C F) (OpHom.map_smul' _) c).symm

theorem mem_consts (J) (c : Y.C) : placed h.ψ J (emb _ F c) ∈ B.consts := h.consts.ge ⟨_, (h.placed_emb J c).symm⟩

theorem exists_κ : ∃ κ : Y.flat.C →ₒ Op A.L, ∀ x : Up Y.C, A.ι (κ x) = limHom h.j.toRingHom x :=
  (exists_factor A.ι (limHom h.j.toRingHom) (mk₃_surjective.forall.2 fun x => limHom_mk _ x ▸ h.tame fun _ => h.consts.ge ⟨_, rfl⟩) fun g => mk₃_surjective.forall.2 fun x => by
    rw [smul_mk₃, limHom_mk, limHom_mk, UltraPower.smul_mk]; exact congrArg _ (funext fun _ => h.j.map_smul' ..))

variable [Serves Y.C F]

theorem exists_conj (J) (x : ℕ → F) : ∃ θ : B.Eˣ, θ.1 ∈ B.consts ∧ θ⁻¹.1 ∈ B.consts ∧ ∀ n, θ * h.ψ (Bunch.incl (x n)) * θ⁻¹.1 = placed h.ψ J (x n) :=
  let ⟨θ, e⟩ := Bunch.exists_conj (K := Y.C) J x
  ⟨.map (h.ψ.comp (emb (Bunch Y.C) _)).toMonoidHom θ, h.consts.ge ⟨θ.1, rfl⟩, h.consts.ge ⟨θ⁻¹.1, rfl⟩,
    fun n => ((map_mul h.ψ ..).trans (congrArg (· * _) (map_mul h.ψ ..))).symm.trans (congrArg h.ψ (e n))⟩

theorem isBezout (J) : IsBezout Y.C (placed h.ψ J) := ⟨fun _ => B.le (h.mem_consts ..), fun x => by
  obtain ⟨_, m, u, int, l, e⟩ := h.bezout (placed h.ψ J x)
  obtain ⟨(c : Y.C), rfl⟩ := h.consts.le m
  obtain ⟨U, sub, count, on⟩ := (lies_move J (Nominal.lies x)).exists_countable
  obtain ⟨g, fix, lies⟩ := Free.exists_into count (Nominal.lies c) J
  obtain ⟨b, -, same⟩ := exists_moved (lies.mono (Set.union_subset (Set.inter_subset_left.trans sub) Set.image_univ.ge))
  obtain ⟨_, ⟨θ, rfl⟩, off, k⟩ := OpField.swaps g U (fun _ => c) count fix
  let φ := h.ψ.toRingHom.comp (Bunch.of (K := F)).toRingHom
  have const (c) : φ (emb Y.C F c) ∈ B.ring := B.le (h.consts.ge ⟨c, rfl⟩)
  refine ⟨b, _, mul_mem (mul_mem (const θ) int) (const θ⁻¹.1), ?_, ?_⟩
  · rw [← Bunch.rank_move J, same, rank_smul]; exact (OpHom.rank_map _ (Bunch.of c)).ge.trans (l.trans (norm_hom ..).le)
  change φ (QuaternionForms.move J x) * φ (emb _ F c) * u = φ (QuaternionForms.move J x) at e
  rw [map_mul, h.placed_emb, same]
  change φ (QuaternionForms.move J x) * φ (emb _ F (g • c)) * _ = φ (QuaternionForms.move J x)
  have comm := (commute_off (K := Y.C) off on).map φ
  simp only [← mul_assoc]
  replace k := congrArg (φ <| emb _ F ·) (k 0)
  simp only [map_mul] at k
  rw [mul_assoc (φ _) _ (φ _), ← k, comm.symm.left_comm, mul_assoc (φ _) _ u, e, comm.eq, mul_assoc, ← map_mul φ, ← map_mul (emb _ F), θ.mul_inv, map_one, map_one, _root_.mul_one]⟩

def sites : Sites T A where
  toLink := (h.isBezout p.J).link h.splits (mk₃_surjective.forall.2 fun x => by rw [emb_mk₃, limHom_mk]; exact h.tame fun _ => h.mem_consts ..) (h.sample _) (h.narrow _)
  site := p.site
  range_site := p.range_site
  smul {g g'} rows site := by
    have keep {g : 𝔖} (rows : ∀ t ∈ B.rows, g t = t) {t} (m : lift g t ∈ Set.range p.J) : t ∈ Set.range p.J := (em _).elim (fun r => lift_fix (rows (bunch t) r) ▸ m) (p.onto ·)
    obtain ⟨G, e⟩ : ∃ G : 𝔖, ∀ t, p.J (G t) = lift g' (p.J t) := ⟨(Equiv.ofInjective _ p.J.injective).symm.permCongr ((lift g').subtypePerm fun t =>
      ⟨keep rows, fun m => keep (g := g'⁻¹) (fun t m => Equiv.Perm.inv_eq_iff_eq.2 (rows t m).symm) (by simpa using m)⟩), fun t => Equiv.apply_ofInjective_symm p.J.injective _⟩
    refine ⟨G, fun t m => p.J.injective ((e t).trans (lift_fix (rows _ (p.rest t m)))), fun t => p.J.injective (by rw [e, p.free, p.free, ← site]; exact (lift_pair ..).symm),
      mk₃_surjective.forall.2 fun x => show limHom _ _ = g' • limHom _ _ from ?_⟩
    rw [smul_mk₃, limHom_mk, limHom_mk, UltraPower.smul_mk]
    exact congrArg _ (funext fun q => (congrArg h.ψ (move_smul p.J e (x q))).trans (h.ψ.map_smul' g' _))
  κ := h.exists_κ.choose
  κ_mem := mk₃_surjective.forall.2 fun x => ⟨_, (h.exists_κ.choose_spec _).trans (limHom_mk _ x), fun _ => h.consts.ge ⟨_, rfl⟩⟩
  ι_κ (x : Up Y.C) := (h.exists_κ.choose_spec (QuaternionForms.move p.site x)).trans <| show limHom h.j.toRingHom (QuaternionForms.move p.site x) = limHom (placed h.ψ p.J) (emb (Up Y.C) _ (QuaternionForms.move T.free x)) by
    rw [limHom_emb, limHom_move, limHom_move]
    refine congrArg (limHom · x) (RingHom.ext fun c => .trans ?_ (h.placed_emb p.J (QuaternionForms.move T.free c)).symm)
    rw [move_trans, show T.free.trans p.J = p.site.trans head from DFunLike.ext _ _ p.free, ← move_trans]; rfl
  own := p.own
  few := p.few
  room := p.room
  infinite := p.infinite
  one {c} o := by
    obtain ⟨x, lies, e⟩ := exists_moved ((lies_move p.J o).mono p.heads)
    refine ⟨x, lies, (h.exists_κ.choose_spec x).trans (.trans ?_ (limHom_emb (placed h.ψ p.J) c).symm)⟩
    replace e := congrArg (limHom ((h.ψ.comp (emb (Bunch Y.C) _)).toRingHom.comp Bunch.of.toRingHom)) e
    rw [limHom_move, limHom_move] at e
    exact (congrArg (limHom · x) (RingHom.ext fun _ => rfl)).trans (e.trans (congrArg (limHom · c) (RingHom.ext fun _ => (h.placed_emb ..).symm)))
  group := h.group
  fixed := mk₃_surjective.forall.2 fun x => ⟨_, limHom_mk _ x, fun _ => h.fixed _⟩

end Host

namespace Sites
variable {T} [Serves Y.C F] [NeZero d] (N : Sites T A) {E : Y.Sheaf H} (tidy : E.IsTidy (𝟙 E.M)) (big : X.IsBig H) (L : Flat fun _ => E.M) (h : T.HasPencils)

def rows (a : Deg H) (c : Grand.Limit.IsConvex a.1) : N.Row L (a + T.deg 1) ⌈T.rank E (a + T.deg 1)⌉₊ :=
  have g := h.generates (a := a + T.deg 1) (v := 1) tidy big L one_pos one_pos (by rwa [add_sub_cancel_right])
  (N.nonempty_row g (g.nonempty_ceil (c.add (T.isConvex zero_le_one)) _).some).some

theorem isThick_rows : (inner (N.rows tidy big L h)).IsThick := by
  have one := T.isConvex zero_le_one
  refine isThick _ (r := fun a => T.rank E (a + T.deg 1)) (fun a c => (N.rows tidy big L h a c).generates.rk_eq (c.add one) _) (fun _ => rfl) (fun e c ε p => ?_)
    fun e c _ => eventually_onto tidy L (sub_add_cancel e _ ▸ c.add one)
  have k (n : ℕ) := eventually_close (e := e + T.deg 1 + n • T.deg 1) tidy ((c.add one).add (map_nsmul T.deg n 1 ▸ T.isConvex (nsmul_nonneg zero_le_one n))) (half_pos p)
  filter_upwards [(Set.finite_Iic 2).eventually_all.2 fun n _ => k n] with θ k a b side eq _
  replace k (n l) := abs_le.1 (k n l (a + T.deg 1 + n • T.deg 1) (b + T.deg 1 + n • T.deg 1) (side.imp (congrArg (· + _ + _)) (congrArg (· + _ + _))) (by rw [eq]; abel)).1
  have := k 0 (by simp); have := k 1 (by simp); have := k 2 (by simp)
  unfold NearSectionPair.rank; rw [abs_le]; constructor <;> linarith

end FormsAsCovers.Summit.Prime.Yoneda.Sites
