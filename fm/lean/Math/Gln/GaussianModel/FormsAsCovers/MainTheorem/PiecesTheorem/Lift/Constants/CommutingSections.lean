import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.UncountableExchange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Filter Set Matrix
open GaussianFoundations.TestsBoundedBy (even odd spare even_or_odd)
open Grand.Variety (ev od)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (ground ground_mem)
open scoped Cardinal

local notation "𝔊" => Laurent.Sym

variable {K : Type} [OpField K] {S T O : Set Site} {g : 𝔊}

theorem exists_swap {N : Type} [Countable N] {x : N → K} (l : ∀ n, Lies S (x n)) (J J' : Site ↪ Site) (room : ∀ T : Set Site, T.Countable → (Oᶜ \ T).Infinite)
    (h : ∀ t ∈ S, J t = J' t ∨ J t ∉ O ∧ J' t ∉ O) : ∃ u : K, IsUnit u ∧ Lies Oᶜ u ∧ ∀ n, u * QuaternionForms.move J (x n) = QuaternionForms.move J' (x n) * u := by
  obtain ⟨S, sub, s, l⟩ := (lies_pi.2 l).exists_countable
  obtain ⟨p, a⟩ := Site.exists_extend s J.injective.injOn
  obtain ⟨q, b⟩ := Site.exists_extend s J'.injective.injOn
  replace h (t) (m : t ∈ S) : p t = q t ∨ p t ∉ O ∧ q t ∉ O := a t m ▸ b t m ▸ h t (sub m)
  have few := (s.image p).union (s.image q)
  obtain ⟨y, all⟩ := Set.countable_iff_exists_subset_range.1 (countable_range (p • x ·))
  obtain ⟨u, unit, off, e⟩ := OpField.swaps (q * p⁻¹) ((p '' S ∪ q '' S) ∩ O) y (few.mono inter_subset_left) <| by
    rintro _ ⟨⟨t, m, rfl⟩ | ⟨t, m, rfl⟩, o⟩
    · simpa using ((h t m).resolve_right (·.1 o)).symm
    nth_rw 1 [← (h t m).resolve_right (·.2 o)]; simp
  obtain ⟨f, fix, inside⟩ := exists_within u few (subset_union_left (t := Oᶜ)) ((room _ few).mono fun _ m => ⟨.inr m.1, m.2⟩)
  refine ⟨f • u, unit.map (MulSemiringAction.toRingHom 𝔊 K f), (inside.inter (off.image f)).mono ?_, fun n => ?_⟩
  · rintro _ ⟨m | m, t, n, rfl⟩ o; exacts [n (f.injective (fix _ m) ▸ ⟨m, o⟩), m o]
  obtain ⟨i, (eq : _ = p • x n)⟩ := all ⟨n, rfl⟩
  rw [QuaternionForms.move_eq J (l.apply n) a, QuaternionForms.move_eq J' (l.apply n) b]
  simpa only [smul_mul', eq, mul_smul, inv_smul_smul, ((l.apply n).image p).fixed fun t m => fix t (.inl m), ((l.apply n).image q).fixed fun t m => fix t (.inr m)]
    using congrArg (f • ·) (e i)

theorem conjugateOddSiteHom_smul {x : K} {R : Set Site} (l : Lies (range odd ∪ even '' (R ∪ S)) x) (d : S ⊆ Rᶜ) (fix : ∀ t ∈ R, g t = t) : conjugateOddSiteHom S g (spare g • x) = oddSiteHom Rᶜ x := by
  rw [buryAt_apply, map_inv, inv_smul_smul, uses_of_lies (lies_oddRelocation_sdiff l) g fun t m => fix t (m.1.resolve_right m.2)]
  refine move_congr l ?_
  rintro _ (⟨t, rfl⟩ | ⟨t, m | m, rfl⟩); simp
  · simp [oddSiteEmbedding_even, m, show t ∉ S from (d · m)]
  simp [oddSiteEmbedding_even, m, show t ∉ R from d m]

variable {B : Ground} {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} (R : Inner Y H A) {a b a' b' : Deg H}
  {s t : ℕ × ℕ × ℕ → Y.Ring}

theorem site_off (t) : R.site t ∉ B.rows := R.range_site.le ⟨t, rfl⟩

theorem exists_over (g : 𝔊) : ∃ f : 𝔊, (∀ t ∈ B.rows, f t = t) ∧ ∀ t, f (R.site t) = R.site (g t) :=
  ⟨g.viaEmbedding R.site, fun t m => g.viaEmbedding_apply_of_notMem _ t (R.range_site.le · m), g.viaEmbedding_apply _⟩

theorem lies_act (p : Joins a b s) (l : Lies S s) (i j) : Lies (B.rows ∪ R.site '' S) (R.act a b s i j) := by
  obtain ⟨T, sub, few, l⟩ := l.exists_countable
  refine ⟨B.rows ∪ R.site '' T, by gcongr, (B.countable.mono subset_union_left).union (few.image _), fun f e => ?_⟩
  obtain ⟨g, k⟩ := R.exists_perm fun t m => e t (.inl m)
  have := R.smul p (fun t m => e t (.inl m)) k
  rw [l.fixed fun t m => R.site.injective ((k t).symm.trans (e _ (.inr ⟨t, m, rfl⟩)))] at this
  exact (congrFun₂ this i j).symm

theorem joins_smul (p : Joins a b s) (g : 𝔊) : Joins a b (g • s) := ⟨p.1, p.2, fun q => Y.hasSwaps.copy g (p.3 q)⟩

variable (c : B.Cell tripleUltrafilter) (m : ℕ)

theorem lies_on (p : Joins a b s) (l : Lies S s) (i j) : Lies (range odd ∪ even '' (B.rows ∪ R.site '' S)) (R.on c m a b s i j) := lies_loc (R.isLocal p i j) (lies_act R p l i j) m

theorem exists_fresh (s : ℕ × ℕ × ℕ → Y.Ring) (few : T.Countable) : ∃ (g : 𝔊) (N : Op (c.Λ m).L →+* Op (c.Λ m).L), Lies (R.site ⁻¹' T)ᶜ (g • s) ∧
    (∀ x, Lies (range odd ∪ even '' (B.rows ∪ T)) x → N x = oddSiteHom ∅ x) ∧ ∀ a b : Deg H, Joins a b s → (R.on c m a b (g • s)).map N = (R.on c m a b s).map (oddSiteHom B.rowsᶜ) := by
  obtain ⟨S, -, cS, l⟩ := (Nominal.lies s).exists_countable
  obtain ⟨g, far⟩ := exists_far cS (few.preimage R.site.injective)
  obtain ⟨f, fix, e⟩ := exists_over R g
  refine ⟨g, conjugateOddSiteHom (R.site '' S) f, (l.image g).mono far.subset_compl_left, fun x o => conjugateOddSiteHom_eq o (Set.disjoint_right.2 ?_), fun a b p => ?_⟩
  · rintro _ ⟨_, ⟨t, n, rfl⟩, rfl⟩; rw [e]; exact fun k => k.elim (site_off R _) (Set.disjoint_right.1 far ⟨t, n, rfl⟩)
  rw [R.on_smul c m p fix e]
  exact Matrix.ext fun i j => conjugateOddSiteHom_smul (lies_on R c m p l i j) (image_subset_iff.2 fun t _ => site_off R t) fix

theorem on_comm (split : B.SplitsAt tripleUltrafilter) (p : Joins a a' s) (q : Joins b b' s) (u : Joins a b t) (v : Joins a' b' t) :
    (R.on c m a' b' t).map (oddSiteHom ∅) * (R.on c m a a' s).map (oddSiteHom B.rowsᶜ) = (R.on c m b b' s).map (oddSiteHom B.rowsᶜ) * (R.on c m a b t).map (oddSiteHom ∅) := by
  obtain ⟨T, -, few, l⟩ := (Nominal.lies t).exists_countable
  obtain ⟨g, N, off, x, y⟩ := exists_fresh R c m s (few.image R.site)
  replace x {a b : Deg H} (u : Joins a b t) : (R.on c m a b t).map N = (R.on c m a b t).map (oddSiteHom ∅) := Matrix.ext fun i j => x _ (lies_on R c m u l i j)
  rw [R.site.injective.preimage_image] at off
  rw [← x u, ← x v, ← y _ _ p, ← y _ _ q, ← Matrix.map_mul, ← Matrix.map_mul, R.on_mul split c m (joins_smul p g) v, R.on_mul split c m u (joins_smul q g),
    show t * g • s = g • s * t from funext₂ fun q n => (((l.apply q).apply n).apart ((off.apply q).apply n) disjoint_compl_right).commute]

theorem loc_comm {I : Type} [Countable I] {𝒰 : Ultrafilter I} {π} (h : 𝒰.map π = tripleUltrafilter) (split : B.SplitsAt 𝒰) (c : B.Cell 𝒰) {x : B.seqs I} {z} (o : B.IsLocal (A.ι z)) (l : Lies T x.1)
    (k : Lies Tᶜ z) : Commute (c.ρ m x) ((c.along π h).loc m (A.ι z)) := by
  replace l : Lies T (UltraPower.mk 𝒰 x.1) := l.of fun g e => (UltraPower.smul_mk ..).trans (congrArg _ e)
  have key := (show Commute (⟨_, split.isLocal x⟩ : split.ring) ⟨_, o.move split h 1⟩ from
    Subtype.ext (l.apart ((B.move h 1).lies_iff.2 (A.ι.lies_iff.2 k)) disjoint_compl_right).commute).map (split.loc c m)
  change Commute (c.loc m _) (c.loc m _) at key
  rwa [split.loc_mk, o.loc_along split h] at key

theorem base_comm {I : Type} [Countable I] {𝒰 : Ultrafilter I} {π} (h : 𝒰.map π = tripleUltrafilter) (split : B.SplitsAt 𝒰) (c : B.Cell 𝒰) (p : Joins a b s) {x : B.seqs I} (l : Lies B.rowsᶜ x.1) (i j) :
    Commute (oddSiteHom ∅ (c.ρ m x)) (oddSiteHom (K := Op (c.Λ m).L) B.rowsᶜ (R.on (c.along π h) m a b s i j)) := by
  obtain ⟨T, sub, few, l⟩ := l.exists_countable
  obtain ⟨g, N, off, u, v⟩ := exists_fresh R (c.along π h) m s few
  have key := loc_comm m h split c (R.isLocal (joins_smul p g) i j) l ((lies_act R (joins_smul p g) off i j).mono (by rintro _ (e | ⟨_, e, rfl⟩) n; exacts [sub n e, e n]))
  exact (congrArg₂ Commute (u _ ((lies_rho (c := c) l m).mono (by gcongr; exact subset_union_right))) (congrFun₂ (v a b p) i j)).mp (Commute.map (M := Op ((c.along π h).Λ m).L) key N)

theorem ground_smul (g : 𝔊) (s) : ground Y (g • s) = g • ground Y s := funext fun n => map_smul (UltraPower.map _ Y.change.hom) g (s n)

def Exchange.Moves (E : Exchange B) (x : Op A.L) : Prop := ∀ (c : B.Cell tripleUltrafilter) m, letI y := conjugateOddSiteHom B.rows E.g (c.ρ m (steady B _ E.v))
  oddSiteHom B.rowsᶜ (c.loc m (A.ι x)) * y = y * od (c.loc m (A.ι x))

set_option maxHeartbeats 800000 in
theorem exists_moves (roomy : IsRoomy ℵ₀ B) (split : B.SplitsAt tripleUltrafilter) {x : Set (Op A.L)} (few : x.Countable) : ∃ E : Exchange B, ∀ z ∈ x, B.IsLocal (A.ι z) → E.Moves z := by
  have := few.to_subtype
  obtain ⟨U, -, cU, lU⟩ := (Nominal.lies (Subtype.val : x → _)).exists_countable
  have l (n : x) : Lies (B.rows ∪ U) n.1 := (lU.apply n).mono subset_union_right
  obtain ⟨E, far, fix, e⟩ := roomy.exists_exchange tripleUltrafilter (fun n : x => A.ι n.1) Cardinal.mk_le_aleph0 ((B.countable.mono subset_union_left).union cU) fun n => A.ι.lies_iff.2 (l n)
  refine ⟨E, fun z n o c m => ?_⟩
  have v := split.isLocal (steady B _ E.v)
  have := congrArg (split.loc c m) (show (⟨_, o⟩ * ⟨_, v⟩ : split.ring) = ⟨_, v⟩ * ⟨_, o.smul E.g⟩ from Subtype.ext (e ⟨z, n⟩))
  rw [(split.loc c m).map_mul, (split.loc c m).map_mul] at this
  simpa only [map_one, one_smul] using oddRelocation_mul_eq_mul_od (h := 1) (lies_loc (c := c) o (l ⟨z, n⟩) m) (lies_rho (lies_steady E.lies) m) subset_union_left far E.into fix (fun _ _ => rfl)
    (by rw [← o.loc_smul, ← split.loc_mk]; exact this)

set_option maxHeartbeats 400000 in
theorem exists_even {N : Type} [Countable N] {a b : N → Deg H} {s : N → X.self.Ring} (p : ∀ n, Joins (a n) (b n) fun _ => ground Y (s n)) : ∃ v : Op (c.Λ m).L, IsUnit v ∧
    (∀ {a b : Deg H} {t}, Joins a b t → Lies (range odd) t → ∀ i j, Commute v (oddSiteHom B.rowsᶜ (R.on c m a b t i j))) ∧
    ∀ n i j, v * oddSiteHom ∅ (R.on c m (a n) (b n) (fun _ => ground Y (s n)) i j) = oddSiteHom B.rowsᶜ (R.on c m (a n) (b n) (fun _ => ground Y fun l => ev (s n l)) i j) * v := by
  obtain ⟨S, -, few, l⟩ := (Nominal.lies s).exists_countable
  obtain ⟨g, same⟩ := Site.exists_extend few even.injective.injOn
  obtain ⟨f, fix, e⟩ := exists_over R g
  have off := site_off R
  obtain ⟨v, unit, on, swap⟩ := exists_swap (O := (range (even <| R.site ·) ∪ range (odd <| even <| R.site <| even ·))ᶜ)
    (fun n : Σ n, Fin (R.n (b n)) × Fin (R.n (a n)) => lies_on R c m (p n.1) ((l.apply n.1).of fun f e => funext fun _ => (ground_smul ..).symm.trans (congrArg _ e)) n.2.1 n.2.2)
    (oddSiteEmbedding ∅) ((spare f).toEmbedding.trans (oddSiteEmbedding B.rowsᶜ)) (fun T k => by
      obtain ⟨U, -, -, i⟩ := exists_room (k.preimage (R.site.trans even).injective)
      exact (i.image (R.site.trans even).injective.injOn).mono (by rintro _ ⟨s, m, rfl⟩; exact ⟨by simp, m.2⟩)) (by
      rintro _ (⟨t, rfl⟩ | ⟨t, n | ⟨t, n, rfl⟩, rfl⟩)
      exacts [.inl (by simp), .inl (by simp [oddSiteEmbedding_even, fix t n, n]), .inr (by simp [oddSiteEmbedding_even, e, same t n, off])])
  refine ⟨v, unit, fun p k i j => (on.apart (QuaternionForms.lies_move (oddSiteEmbedding B.rowsᶜ) (lies_on R c m p k i j)) (Set.disjoint_right.2 ?_)).commute, fun n i j => (swap ⟨n, i, j⟩).trans (congrArg (· * v) ?_)⟩
  · rintro _ ⟨_, ⟨t, rfl⟩ | ⟨t, n | ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exacts [by simp, by simpa [oddSiteEmbedding_even, n] using fun x (e : R.site x = t) => off x (e ▸ n), by simp [oddSiteEmbedding_even, off]]
  rw [show (fun _ : ℕ × ℕ × ℕ => ground Y fun l => ev (s n l)) = g • fun _ => ground Y (s n) from funext fun _ =>
    (congrArg _ (funext fun k => QuaternionForms.move_eq even ((l.apply n).apply k) same)).trans (ground_smul g (s n)), R.on_smul c m (p n) fix e]
  exact (move_move ..).symm.trans (congrArg _ (smul_eq_move ..).symm)

end FormsAsCovers.Summit.Prime.Lift
