import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.ExtensionsSymmetries

namespace FormsAsCovers.Blur.ModuleRanks.Models
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span)
variable {K F F' 𝔻 ι : Type} [OpField K] [OpField F] [OpField F'] [Consts K F] [Consts K F'] [AddCommGroup 𝔻] [Fintype ι] {ν ν' r : ℝ} {d : ℕ} {ω ω' : ℕ → ℝ}
  {τ τ' : ℚ} {X : Tower K F late Unit d} {B B' : Base K F F F'} {P Q : ℚ → ℕ → F} {e e' : ℚ → ℕ → K} {i j : ℕ → ℕ} {a b : ℚ × ℚ} {f : UltraPower F' late}

structure Base.Plain (B : Base K F F F') : Prop where
  k : B.k = emb K F
  x (a : K) : B.x (emb K F a) = emb K F' a

theorem Base.Plain.y (h : B.Plain) (a) : B.y (emb K F a) = emb K F' a := by rw [B.comm, h.k, h.x]

variable (X B) in
def pads (a : ℚ × ℚ) (j i : ℕ) : Set F' := tens (B.y '' X.pad (fun _ => a.1) j) (B.x '' X.pad (fun _ => a.2) i)

variable (X B) in
def Mixed (r : ℝ) (z : ℕ → F') (a : ℚ × ℚ) (w : ι → ℕ → F') (b : ι → ℚ × ℚ) : Prop := ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ j in late, ∀ᶠ i in late,
  Close K ε ((X.κ j * X.κ i : ℕ) * (r + ε)) (tens {z m} (pads X B a j i)) (⋃ k, tens {w k m} (pads X B (b k) j i))

variable (X B) in
def Sends (f : UltraPower F' late) (a b : ℚ × ℚ) : Prop := ∀ z, .mk late z = f → Mixed X B 0 z a (fun (_ : Unit) _ => 1) fun _ => b

variable (B) in
abbrev Joint (ω ω' : ℕ → ℝ) (P : ℚ → ℕ → F) (e : ℚ → ℕ → K) (Q : ℚ → ℕ → F) (e' : ℚ → ℕ → K) (a b : ℚ × ℚ) := Carries (emb K F') (fun m => ω m * ω' m)
  (fun m => ev (B.y (P a.1 m)) * od (B.x (Q a.2 m))) (fun m => ev (B.y (P b.1 m)) * od (B.x (Q b.2 m))) fun m => ev (e b.1 m) * od (e' b.2 m)

omit [Fintype ι] in
theorem Mixed.wide {z} {w : ι → _} {b} (h : Mixed X B r z a w b) (pν : 0 < ν) (pν' : 0 < ν') : ∀ᶠ j in fast, ∀ᶠ i in fast,
    Wide K (fun m => level X ν j m * level X ν' i m) (ν / X.v * (ν' / X.v) * r) (fun m => tens {z m} (pads X B a (j m) (i m)))
      fun m => ⋃ k, tens {w k m} (pads X B (b k) (j m) (i m)) := by
  have v := X.v_pos
  filter_upwards [eventually_fast h fun _ _ _ _ l h => h.mono fun _ h => h.wider l] with j h
  filter_upwards [eventually_fast h fun _ _ _ _ l h => h.wider l] with i k η p
  refine (k (min η (η / (ν / X.v * (ν' / X.v)))) (by positivity)).mono fun m k => k.weaken (min_le_left ..) ?_
  grw [min_le_right]; exact le_of_eq (by unfold level; push_cast; field_simp)

section
variable (plain : B.Plain) (x : Frames X ν τ j P e) (x' : Frames X ν' τ' i Q e')
include plain x x'

theorem exists_joint [Serves K F'] (fine : Fine (level X ν j)) (fine' : Fine (level X ν' i)) : ∃ (θ : ℕ → F'ˣ) (r : ℚ × ℚ → ℝ), ∀ a ≤ (τ, τ'),
    IsFrame (fun m => level X ν j m * level X ν' i m) (r a) (fun m => cut K (level X ν j m * level X ν' i m) (pads X B a (j m) (i m)))
      (fun m => θ m * (ev (B.y (P a.1 m)) * od (B.x (Q a.2 m)))) fun m => ev (e a.1 m) * od (e' a.2 m) := by
  replace x (t l) := (x t l).hom B.y plain.y
  replace x' (t l) := (x' t l).hom B.x plain.x
  simp only [cut, image_tens, image_singleton, plain.x, plain.y] at x x'
  refine (IsFrame.like (S := Iic (τ, τ')) (fun a l => (x a.1 l.1).tens (x' a.2 l.2) ((x _ l.1).slim_cut_of_isFrame fine) ((x' _ l.2).slim_cut_of_isFrame fine')) ?_).imp fun _ h => ⟨_, h⟩
  filter_upwards [fine.rank (K := K), fine'.rank (K := K), (fine.mul fine').rank (K := K)] with m a b c
  exact like_middle (fun _ => (X.finite ..).image _) (fun _ => (X.finite ..).image _) (by rw [a, b, c])

theorem Good.factor {ζ π} (good : Good X B ν j) (fine : Fine (level X ν' i)) (la : a ≤ (τ, τ')) (lb : b ≤ (τ, τ')) (h : B.Carries (level X ν j) P e a.1 b.1 f ζ)
    (k : Joint B (level X ν j) (level X ν' i) P e Q e' a b f π) : Carries (emb K F) (level X ν' i) (Q a.2) (Q b.2) (e' b.2) ζ (exists_regroup.choose⁻¹ • π) :=
  plain.k ▸ Carries.factor (plain.k ▸ plain.x) (good.embeds x lb.1) (by
    filter_upwards [fine _ one_half_pos, (x' _ la.2).share, (x' _ lb.2).share] with _ a b c using ⟨a.1, a.2, b, c⟩) (x' _ lb.2).idem (good.embeds x la.1).share h k

end
variable [Serves K F] [Serves K F'] [NeZero d]

theorem Sends.eventually (h : Sends X B f a b) (plain : B.Plain) (pν : 0 < ν) (pν' : 0 < ν') : ∀ᶠ j in fast, ∀ᶠ i in fast, ∀ ⦃τ τ' P e Q e'⦄,
    Frames X ν τ j P e → Frames X ν' τ' i Q e' → a ≤ (τ, τ') → b ≤ (τ, τ') → ∃ π, Joint B (level X ν j) (level X ν' i) P e Q e' a b f π := by
  let _ : Consts K K := ⟨.id _⟩
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late f
  filter_upwards [eventually_fine X pν, (h z rfl).wide pν pν'] with j fine h
  filter_upwards [eventually_fine X pν', h] with i fine' h τ τ' P e Q e' x x' la lb
  obtain ⟨θ, r, k⟩ := exists_joint plain x x' fine fine'
  simp only [iUnion_const, singleton_one, one_tens, mul_zero] at h
  exact (h.exists_carries (K := K) (fun _ => rfl) (fine.mul fine') (k a la) (k b lb)).imp fun _ h => by
    simpa only [Units.inv_mul_cancel_left] using! h.left fun m => (θ m)⁻¹.1

theorem im_le_of_carries {ζ} {a b : ℚ} (pν : 0 < ν) (la : a ≤ τ) (lb : b ≤ τ)
    (h : ∀ᶠ i in fast, ∃ Q e π, Frames X ν τ i Q e ∧ Carries (emb K F) (level X ν i) (Q a) (Q b) (e b) ζ π) : X.im ζ (real fun _ => a) ≤ X.Γ (real fun _ => b) := by
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late ζ
  refine X.mk_im_le fun ε p => by_contra fun bad => ?_
  simp only [← Ultrafilter.eventually_not, approx_rat] at bad
  obtain ⟨i, ⟨fine, Q, e, π, x, h⟩, bad⟩ := (((eventually_fine X pν).and h).and (Steady.eventually_fast bad)).exists
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late π
  have mid : Near K (level X ν i) 0 (fun m => tens {z m} {Q a m}) fun m => tens {1} {Q b m} := fun η p => ((h.null (x a la).share).small p).mono fun m h => by
    beta_reduce; rw [tens_pair, tens_pair, zero_add, map_one, one_mul]
    exact (h.close.subset le_rfl (empty_subset {od (Q b m)})).union.mono (singleton_subset_iff.2 (mem_of_eq_of_mem (sub_add_cancel ..).symm
      (add_mem (subset_span (.inr rfl)) (Submodule.smul_mem _ (MulOpposite.op (c m)) (subset_span (.inl rfl)))))) subset_span
  obtain ⟨g, eq⟩ := exists_assoc
  have assoc (A B C : Set F) : (g⁻¹ • ·) '' tens A (tens B C) = tens (tens A B) C := by
    simp only [tens_eq, image_image2]
    exact .symm (image2_assoc fun a b c => by rw [eq_inv_smul_iff]; simp only [map_mul, smul_mul', (eq _).1, (eq _).2.1, (eq _).2.2, mul_assoc])
  have := (((x a la).ge.left z).trans (mid.trans ((x b lb).le.left 1))).imp fun _ _ _ h => h.copy g⁻¹
  simp only [cut, assoc, Pi.one_apply, singleton_one, add_zero] at this
  have v := X.v_pos
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (X.v / ν + 1)
  obtain ⟨m, bad, k⟩ := (bad.and (this.wide_of_tens fine fine.rank (fun _ => (finite_tens (finite_singleton _) (X.finite ..)).union (finite_tens finite_one (X.finite ..))) η q)).exists
  simp only [one_tens] at k
  exact bad (((k.weaken le_rfl (le_of_eq (by unfold level; field_simp; ring))).excess (r := X.v / ν * η) (by positivity)).trans (by linarith))

variable {p : 𝔻 → ℚ} {𝓢 : Graded 𝔻 (UltraPower F' late)} {Φ Φ' : 𝔻 → 𝔻 → UltraPower F' late → UltraPower F late} {𝓡 𝓡' : Graded ℚ (UltraPower F late)}
  {π π' : ℚ → ℚ → UltraPower F late → UltraPower K late}

namespace Comes
variable (h : Comes X B p ν τ 𝓢 Φ) (plain : B.Plain)
include h plain

theorem im_le {a b f s t} (m : f ∈ 𝓢.sec (b - a)) (la : p a ≤ τ) (lb : p b ≤ τ) (sends : Sends X B f (p a, s) (p b, t)) :
    X.im (Φ a b f) (real fun _ => s) ≤ X.Γ (real fun _ => t) := by
  obtain ⟨τ', z, ls, lt⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop s).and (eventually_ge_atTop t))).exists
  obtain ⟨ν', pν, small⟩ := exists_pos_mul_lt one_pos ((τ' : ℝ) ^ d)
  obtain ⟨j, ⟨good, P, e, x, g⟩, k⟩ := (((eventually_good X B h.pos).and h.frames).and (sends.eventually plain h.pos pν)).exists
  refine im_le_of_carries pν ls lt ?_
  filter_upwards [k, eventually_fine X pν, eventually_frames X pν z (by linarith)] with i k fine ⟨Q, e', x'⟩
  exact ⟨Q, e', _, x', good.factor plain x x' (a := (_, _)) (b := (_, _)) fine ⟨la, ls⟩ ⟨lb, lt⟩ (g m la lb) (k x x' ⟨la, ls⟩ ⟨lb, lt⟩).choose_spec⟩

theorem exists_eq (h' : Comes X (.self K F) id ν' τ' 𝓡 π) {z : Option ι → ℕ → F'} {a : Option ι → 𝔻} {s : Option ι → ℚ} {b t}
    (m : ∀ k, .mk late (z k) ∈ 𝓢.sec (b - a k)) (m' : ∀ k, Φ (a k) b (.mk late (z k)) ∈ 𝓡.sec (t - s k)) (la : ∀ k, (p (a k), s k) ≤ (τ, τ')) (lb : (p b, t) ≤ (τ, τ'))
    (sends : ∀ k, Sends X B (.mk late (z k)) (p (a k), s k) (p b, t)) (mixed : Mixed X B r (z none) (p (a none), s none) (z <| some ·) fun k => (p (a k), s k)) :
    let ζ k := π (s k) t (Φ (a k) b (.mk late (z k))); ∃ (u : _) (c : ι → _), ‖u‖ ≤ ν / X.v * (ν' / X.v) * r ∧ ζ none = ζ none * u + ∑ k, ζ (some k) * c k := by
  let _ : Consts K K := ⟨.id _⟩
  obtain ⟨j, ⟨good, P, e, x, g⟩, k, wide⟩ := (((eventually_good X B h.pos).and h.frames).and
    ((eventually_all.2 fun k => (sends k).eventually plain h.pos h'.pos).and (mixed.wide h.pos h'.pos))).exists
  obtain ⟨i, ⟨self, Q, e', x', g'⟩, k, wide⟩ := (((eventually_good X (.self K F) h'.pos).and h'.frames).and ((eventually_all.2 k).and wide)).exists
  obtain ⟨θ, _, frames⟩ := exists_joint plain x x' good.fine self.fine
  choose ξ joint using fun n => k n x x' (la n) lb
  have eq (n) := self.unique x' (g' (m' n) (la n).2 lb.2) (good.factor plain x x' self.fine (la n) lb (g (m n) (la n).1 lb.1) (joint n)) (la n).2 lb.2
  obtain ⟨u, c, l, k⟩ := (wide.inherit (K := K) (fun _ => rfl) (good.fine.mul self.fine) (frames _ (la none)) fun k => frames _ (la (some k))).exists_eq (fun {c} null => by
      have := Carries.of_null (P := fun m => θ m * (ev (B.y (P (p b) m)) * od (B.x (Q t m)))) (z := 0) (c := c) (frames _ lb).idem (frames _ lb).fix
        ((null.mul_left (-1)).congr fun _ => by simp)
      have := good.factor plain x x' self.fine lb lb (.zero ((good.fine 1 one_pos).mono fun _ h => h.1.le))
        (by simpa only [Units.inv_mul_cancel_left, map_zero] using! this.left fun m => (θ m)⁻¹.1)
      rw [← oddEmbedding_mk]; exact (smul_eq_zero_iff_eq _).1 (self.unique x' this (.zero ((self.fine 1 one_pos).mono fun _ h => h.1.le)) lb.2 lb.2))
    ((joint none).left (θ · |>.1)) (fun k => (joint (some k)).left (θ · |>.1)) (frames _ (la none)).share fun k => (frames _ (la (some k))).share
  exact ⟨exists_regroup.choose⁻¹ • u, (exists_regroup.choose⁻¹ • c ·), by rwa [rank_smul],
    by simpa only [eq, smul_add, smul_mul', Finset.smul_sum] using congrArg (exists_regroup.choose⁻¹ • ·) k⟩

end Comes

theorem exists_into {S T V : Set Site} (t : T.Countable) (v : V.Countable) (u : ¬S.Countable) : ∃ g : 𝔖, (∀ s ∈ T, g s = s) ∧ ∀ s ∈ V, s ∉ T → g s ∈ S := by
  classical
  obtain ⟨e, j⟩ := Set.Infinite.natEmbedding (S \ T) fun f => u ((f.countable.union t).mono (by simp))
  obtain ⟨k, i⟩ := countable_iff_exists_injOn.1 v
  refine (Site.exists_extend (t.union v) (f := fun s => if s ∈ T then s else e (k s)) fun a p b q h => ?_).imp fun g h => ?_
  · have := (e (k a)).2.2; have := (e (k b)).2.2
    dsimp only at h; split_ifs at h with m n n
    exacts [h, by grind, by grind, i (p.resolve_left m) (q.resolve_left n) (j (Subtype.ext h))]
  · exact ⟨by simp +contextual [h], by simp +contextual [h, (e _).2.1]⟩

theorem exists_swap_off {𝔻 : Type} [Countable 𝔻] {S : Set Site} {g : 𝔖} (big : ¬Sᶜ.Countable) (fix : ∀ s ∈ S, g s = s) (z : 𝔻 → K) : ∃ θ : Kˣ, Lies Sᶜ θ.1 ∧ ∀ n, θ * z n = g • z n * θ := by
  obtain ⟨T, count, l⟩ := exists_lies (z, g • z)
  obtain ⟨w, sub⟩ := countable_iff_exists_subset_range.1 (countable_range z)
  obtain ⟨θ, unit, off, eq⟩ := OpField.swaps g (T ∩ S) w (count.mono inter_subset_left) fun s m => fix s m.2
  obtain ⟨V, le, c, on⟩ := off.exists_countable
  obtain ⟨σ, same, into⟩ := exists_into count c big
  refine ⟨(unit.map (MulSemiringAction.toRingHom 𝔖 K σ)).unit, (on.image σ).mono (image_subset_iff.2 fun s m => ?_), fun n => ?_⟩
  · by_cases i : s ∈ T
    · exact mem_preimage.2 ((same s i).symm ▸ fun k => le m ⟨i, k⟩)
    · exact into s m i
  obtain ⟨k, e⟩ := sub ⟨n, rfl⟩
  simpa only [e, smul_mul', ((lies_prod.1 l).1.apply n).fixed same, show σ • g • z n = g • z n from ((lies_prod.1 l).2.apply n).fixed same] using! congrArg (σ • ·) (eq k)

set_option maxHeartbeats 800000 in
theorem Comes.mirror {𝓢 : Graded (ℚ × ℚ) (UltraPower F' late)} {Φ Φ' 𝔞} (h : Comes X B Prod.fst ν τ 𝓢 Φ) (h' : Comes X B' Prod.snd ν' τ' 𝓢 Φ') (plain : B.Plain)
    (plain' : B'.Plain) (ey : B'.y = B.x) (ex : B'.x = B.y) (k : Comes X (.self K F) id ν' τ' 𝓡 π) (k' : Comes X (.self K F) id ν τ 𝓡' π')
    (m : ∀ a b, ∀ f ∈ 𝓢.sec (b - a), Φ a b f ∈ 𝓡.sec (b.2 - a.2) ∧ Φ' a b f ∈ 𝓡'.sec (b.1 - a.1)) (sub : 𝔞 ⊆ 𝓢.all) (count : 𝔞.Countable)
    (sends : ∀ a b, ∀ f ∈ 𝓢.sec (b - a), Sends X B f a b) : ∃ u : ℚ × ℚ → (UltraPower K late)ˣ, (∀ a, Lies (range fun s => even (even s))ᶜ (u a).1) ∧
      ∀ ⦃a b f⦄, (b - a, f) ∈ 𝔞 → a ≤ (τ, τ') → b ≤ (τ, τ') → u b * π a.2 b.2 (Φ a b f) = π' a.1 b.1 (Φ' a b f) * u a := by
  let I := {n : (ℚ × ℚ) × (ℚ × ℚ) × 𝔞 // n.2.2.1.2 ∈ 𝓢.sec (n.2.1 - n.1) ∧ n.1 ≤ (τ, τ') ∧ n.2.1 ≤ (τ, τ')}
  have := count.to_subtype
  obtain ⟨j, ⟨good, P, e, x, g⟩, all⟩ := (((eventually_good X B h.pos).and h.frames).and
    (eventually_countable_forall.2 fun n : I => (sends _ _ _ n.2.1).eventually plain h.pos k.pos)).exists
  obtain ⟨i, ⟨⟨self, Q, e', x', g'⟩, good', Q', _, y, gy⟩, all⟩ := ((((eventually_good X (.self K F) k.pos).and k.frames).and ((eventually_good X B' k.pos).and h'.frames)).and
    (eventually_countable_forall.2 all)).exists
  choose ξ joint using fun n => all n x x' n.2.2.1 n.2.2.2
  obtain ⟨T, c, lies⟩ := exists_lies ξ
  obtain ⟨j', ⟨self', P', _, z, gz⟩, u, θ, off, apart, l, x''⟩ := (((eventually_good X (.self K F) h.pos).and k'.frames).and
    (good.isLate.transfer h.pos x (c.preimage (odd.injective.comp even.injective)))).exists
  obtain ⟨c₁, change₁⟩ := good'.change y self x'
  obtain ⟨c₂, change₂⟩ := self'.change x'' self' z
  have out (s) : odd s ∉ range fun s => even (even s) := fun ⟨_, e⟩ => even_ne_odd _ _ e
  obtain ⟨w, on, swap⟩ := exists_swap_off (S := range fun s => even (even s)) (g := exists_regroup.choose⁻¹ * exists_flip.choose * exists_regroup.choose)
    (fun c => not_countable_univ ((c.preimage odd.injective).mono fun s _ => out s)) (forall_mem_range.2 fun s => by
      simp only [Equiv.Perm.mul_apply, exists_regroup.choose_spec.1, exists_flip.choose_spec.1, Equiv.Perm.inv_eq_iff_eq]) (exists_regroup.choose⁻¹ • ξ ·)
  refine ⟨fun a => (c₂ a.1).map od.toMonoidHom * (c₁ a.2)⁻¹.map (ev.comp od).toMonoidHom * w, fun a => (lying _ _).mul_mem ((lying _ _).mul_mem
    ((lies_move odd (Nominal.lies (c₂ a.1).1)).mono (image_subset_iff.2 fun s _ => out s)) ((lies_move even (lies_move odd (Nominal.lies (c₁ a.2)⁻¹.1))).mono ?_)) on, fun a b f mem la lb => ?_⟩
  · rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩ ⟨_, e⟩; exact even_ne_odd _ _ (even.injective e)
  let n : I := ⟨(a, b, ⟨_, mem⟩), sub mem, la, lb⟩
  have later : Joint B' (level X ν' i) (level X ν j') Q e' (fun t m => θ m * (u m * P t m)) e a.swap b.swap f (exists_flip.choose • ξ n) := Carries.flip (by
    simpa only [ex, ey, map_mul, mul_assoc] using! Carries.tensor (joint n) (u := fun m => ev (B.y (u m))) (ω' := fun m => level X ν' i m * level X ν j' m)
      ((x _ la.1).share.mp <| (x' _ la.2).share.mono fun m s t => by rw [norm_even_mul_odd, B.y.rank_map, B.x.rank_map]; exact mul_le_mul t s (norm_nonneg _) ((norm_nonneg _).trans t))
      (fun m => by constructor <;> exact (apart_move (B.y.apart (B.y.apart (apart _ m).symm).symm) _).mul (apart_even_odd₂ ..).symm)
      ⟨T, lies.apply n, lies_pi.2 fun m => (lies_move odd (lies_move even (B.y.lies_iff.2 (off.apply m)))).mono (by rintro _ ⟨_, ⟨s, k, rfl⟩, rfl⟩; exact k)⟩
      (l.mp <| (self.fine 1 one_pos).mono fun m p l => by rw [norm_hom, B.y.rank_map]; nlinarith [p.1]) fun m => ev (B.y (θ m)))
  have two := (good'.factor plain' x' x'' self'.fine (a := a.swap) (b := b.swap) la.symm lb.symm (change₁ la.2 lb.2 (gy (sub mem) la.2 lb.2)) later).sandwich
    (od (c₁ b.2)⁻¹.1) (od (c₁ a.2).1)
  have same (c) : UltraPower.map late (emb K F) (od c) = B'.odd c := plain'.k ▸ map_oddEmbedding ..
  have simple (c) : (Base.self K F).odd c = od c := by simp [Base.odd]
  dsimp only [Prod.swap] at two
  rw [same, same, ← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc, ← map_mul, Units.inv_mul, Units.inv_mul, map_one, one_mul, mul_one] at two
  rw [self'.unique z (gz (m a b f (sub mem)).2 la.1 lb.1) (change₂ la.1 lb.1 two) la.1 lb.1,
    self.unique x' (g' (m a b f (sub mem)).1 la.2 lb.2) (good.factor plain x x' self.fine la lb (g (sub mem) la.1 lb.1) (joint n)) la.2 lb.2]
  replace swap := swap n
  simp only [mul_smul, smul_inv_smul] at swap
  have cancel (φ : UltraPower K late →+* UltraPower K late) (c : (UltraPower K late)ˣ) (s) : φ c⁻¹.1 * (φ c * s) = s ∧ φ c * (φ c⁻¹.1 * s) = s := by simp [← mul_assoc, ← map_mul]
  change od (c₂ b.1).1 * ev (od (c₁ b.2)⁻¹.1) * w * _ = _ * (od (c₂ a.1).1 * ev (od (c₁ a.2)⁻¹.1) * w)
  simp only [id, simple, mul_assoc, swap, (cancel od _ _).1, show ∀ s, ev (od (c₁ a.2).1) * (ev (od (c₁ a.2)⁻¹.1) * s) = s from fun s => (cancel (ev.comp od) _ s).2]

end FormsAsCovers.Blur.ModuleRanks.Models
