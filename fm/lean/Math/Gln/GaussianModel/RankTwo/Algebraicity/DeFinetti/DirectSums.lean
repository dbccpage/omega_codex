import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.ClosedConvexFlags
import Gln.GaussianModel.MaassForms.RemoteFields.Point.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.SubmoduleInequality

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Lin.Sub
open Remote (Summand)

variable {F L Ω M : Lin} [Tensor F] [Tensor L] [Tensor Ω] [Tensor M] {α ι κ μ : Type} [Finite α] [Finite ι] [Finite κ] [Finite μ] {j : SitedFieldEmbedding F Ω} {i : SitedFieldEmbedding F M}

namespace Below
variable {y : GaussianFoundations.Flag (Ω.Sub ι)} {x : GaussianFoundations.Flag (M.Sub ι)} {y' : GaussianFoundations.Flag (Ω.Sub κ)} {x' : GaussianFoundations.Flag (M.Sub κ)} (h : Below j i y x)
include h

theorem of_steps (k : ∀ Z, ∃ Z', ∃ c ≥ 0, ∀ t, rk (x' t ⊓ i Z) - rk (y' t ⊓ j Z) = c * (rk (x t ⊓ i Z') - rk (y t ⊓ j Z'))) : Below j i y' x' := fun Z => by
  obtain ⟨Z', c, c0, e⟩ := k Z
  rw [← sub_nonneg, ((integrates_meanOn ..).sub (integrates_meanOn ..)).unique (((integrates_meanOn x (i Z')).sub (integrates_meanOn y (j Z'))).mul c) (by simpa)]
  exact mul_nonneg c0 (sub_nonneg.2 (h Z'))

protected theorem relImage {Ψ : F.Sub (ι ⊕ κ)} (n : Ψ.comap .inl = ⊥) (a : ∀ t, y' t = (j Ψ).relImage (y t)) (b : ∀ t, x' t = (i Ψ).relImage (x t)) :
    Below j i y' x' := h.of_steps fun Z => by
  have key {N : Lin} [Tensor N] (σ : SitedFieldEmbedding F N) (X : N.Sub ι) :
      rk ((σ Ψ).relImage X ⊓ σ Z) = rk (X ⊓ σ ((Ψ ⊓ Z.comap .snd).map .fst)) + rk ((Ψ ⊓ Z.comap .snd).comap .inr) := by
    have e : (σ Ψ).relImage X ⊓ σ Z = (σ (Ψ ⊓ Z.comap .snd)).relImage X := by clear * -; ext; simp; grind
    rw [e, rk_relImage, ← Hom.map_comap, ← Hom.map_comap, ← Hom.map_map, comap_inf .inl, n, σ.rk_eq]; simp
  exact ⟨(Ψ ⊓ Z.comap .snd).map .fst, 1, zero_le_one, fun t => by rw [a, b, key, key]; ring⟩

protected theorem comap (f : Mat κ ι) (a : ∀ t, y' t = (y t).comap f) (b : ∀ t, x' t = (x t).comap f) : Below j i y' x' :=
  h.relImage (Ψ := (relOfMat f).relSymm) (by simp [← relPreimage_bot]) (by simpa) (by simpa)

protected theorem const [IsRich F] (κ : Type) [Finite κ] : Below j i (piFlag fun _ : κ => y) (piFlag fun _ => x) := h.of_steps fun Z => by
  cases isEmpty_or_nonempty κ
  · exact ⟨⊥, 0, le_rfl, by simp [show Z = ⊥ from bot_unique fun _ _ => mem_bot.2 (Subsingleton.elim ..)]⟩
  obtain ⟨S, s, o⟩ := exists_sites ![y]; obtain ⟨T, t, o'⟩ := exists_sites ![x]; obtain ⟨U, u, oz⟩ := exists_on Z
  obtain ⟨Φ, p, -, q⟩ := (rich_top (Ω := F)).ample.exists_packing κ ((s.union t).union u)
  have key {N : Lin} [Tensor N] (σ : SitedFieldEmbedding F N) (X : N.Sub ι) (o : On (S ∪ T) X) :
      rk (.pi (fun _ : κ => X) ⊓ σ Z) = Nat.card κ * rk (X ⊓ σ (pack (packAlong ι Φ) (Z.reindex (.prodComm ..)))) := by
    have p := p.hom σ.toHom; have oz : On (S ∪ T ∪ U) _ := σ.on (On.inr oz); have q := σ.on q; replace o : On (_ ∪ U) _ := On.inl o
    rw [mul_comm, ← div_eq_iff (by exact_mod_cast Nat.card_pos.ne'), ← rk_reindex (.prodComm ..),
      show (.pi (fun _ : κ => X) ⊓ σ Z).reindex (.prodComm ..) = X.left κ ⊓ (σ Z).reindex (.prodComm ..) by ext; simp,
      ← p.rk_packAlong (On.indep_compl (by in_class) q), (p.along ι).pack_inf, p.pack_left (On.indep_compl o q)]; simp
  exact ⟨_, _, (Nat.card κ).cast_nonneg, fun t => (congrArg₂ _ (key i _ (On.inr (o' 0 t))) (key j _ (On.inl (o 0 t)))).trans (mul_sub ..).symm⟩

end Below

theorem Below.of_const {y : GaussianFoundations.Flag (Ω.Sub ι)} {x} (h : Below j i (piFlag fun _ : Unit => y) (piFlag fun _ => x)) : Below j i y x :=
  h.comap (.pull Prod.snd) (fun _ => by ext; simp) fun _ => by ext; simp

def restrict (s : Mat ι κ) (p : Mat κ ι) (h : ∀ {M : Type} [AddCommGroup M] (x : ι → M), p.app (s.app x) = x) : Flag.Map (L.Sub κ) (L.Sub ι) :=
  ⟨comap s, fun _ _ => comap_mono s, bot_unique fun x m => by rw [← h x, mem_bot.1 (mem_comap.1 m)]; simp, by simp, 1, fun X Y l => by
    simpa [exc, l, comap_mono s l] using excess_comap_le₄ s Y X⟩

@[simp] theorem restrict_apply (s : Mat ι κ) (p h) (X : L.Sub κ) : restrict s p h X = X.comap s := rfl

abbrev summand {Y : Ω.Sub ι} {T : Ω.Sub κ} (r : Summand Y T) : Flag.Map (L.Sub κ) (L.Sub ι) := restrict r.s r.p r.inv

variable {Θ : L.Sub (κ ⊕ κ)} {P : Spins}

theorem rk_spread (h : Packs Θ ⊤) (X : L.Sub Unit) : rk (pack Θ (X.pow κ)) = Nat.card κ * rk X := by simp [h.rk_pack]

def spread (h : Packs Θ ⊤) : Flag.Map (L.Sub Unit) (L.Sub κ) := .ofScale _ (fun _ _ _ => by gcongr) (by simp [h.pack_top]) _ (rk_spread h)

@[simp] theorem spread_apply (h : Packs Θ ⊤) (X) : spread h X = pack Θ (X.pow κ) := rfl

theorem packs_top (h : Packs Θ ⊤) (φ : Emb L M) : Packs (φ Θ) ⊤ := by
  have g := GraphIso.hom ⟨h.map_fst, h.comap_inl, h.map_snd, bot_unique fun _ m => mem_bot.2 ((h.zero_iff (mem_comap_inr.1 m)).1 rfl)⟩ φ.toHom
  simp only [pow_top, Lax.map_top, Lax.map_bot] at g
  exact ⟨fun _ => iff_of_true (g.mem_source.1 trivial) (by simp), fun _ => g.mem_target.1 trivial,
    fun m => ⟨by rintro rfl; exact mem_bot.1 (g.mem_slack.2 m), by rintro rfl; exact mem_bot.1 (g.mem_kernel.2 m)⟩⟩

theorem exists_spread {Φ : F.Sub (κ ⊕ Unit)} (h : IsPacking Φ) : ∃ Θ : F.Sub (κ ⊕ κ), Packs Θ ⊤ ∧ (∀ C : Class F, C Φ → C Θ) ∧
    ∀ T, Indep T (j Φ) → pack (j Θ) ((pack (j Φ) T).pow κ) = T := by
  let Θ {L : Lin} (Φ : L.Sub (κ ⊕ Unit)) := ((packAlong κ Φ).relComp (relOfMat (.pull Prod.swap))).relComp (packAlong κ Φ).relSymm
  have e {L : Lin} {Φ : L.Sub (κ ⊕ Unit)} {v u} : Sum.elim v u ∈ Θ Φ ↔ ∃ w, Sum.elim w v ∈ packAlong κ Φ ∧ Sum.elim (w ·.swap) u ∈ packAlong κ Φ :=
    rel_relComp.trans (by simp; rfl)
  have p := h.along κ
  have packs : Packs (Θ Φ) ⊤ := by
    refine ⟨fun v => iff_of_true ?_ (by simp), fun u => ?_, fun m => ?_⟩
    · obtain ⟨w, m⟩ := p.target v
      exact ((p.source (w ·.swap)).2 (mem_pow.2 fun k => mem_pow.1 ((p.source w).1 ⟨_, m⟩) k.swap)).imp fun _ k => e.2 ⟨w, m, k⟩
    · obtain ⟨w, m⟩ := p.target u
      exact ((p.source (w ·.swap)).2 (mem_pow.2 fun k => mem_pow.1 ((p.source w).1 ⟨_, m⟩) k.swap)).imp fun _ k => e.2 ⟨_, k, m⟩
    obtain ⟨w, a, b⟩ := e.1 m
    rw [← p.zero_iff a, ← p.zero_iff b]; exact ⟨fun h => funext fun k => congrFun h k.swap, fun h => funext fun k => congrFun h k.swap⟩
  refine ⟨_, packs, fun C c => C.relComp (C.relComp (C.packAlong c) (Class.relOfMat _)) (C.relSymm (C.packAlong c)),
    fun T d => (packs_top packs j.toEmb).pack_eq fun v u m => ?_⟩
  obtain ⟨w, a, b⟩ := e.1 ((show j (Θ Φ) = Θ (j Φ) by simp [Θ]) ▸ m)
  replace h := h.hom j.toHom
  conv_rhs => rw [← h.pack_left d, (h.along κ).mem_pack_iff b, mem_left]
  exact mem_pow.trans (forall_congr' fun k => h.packs.mem_pack_iff (mem_packAlong.1 a k))

variable {T : Ω.Sub κ}

theorem Below.le_comap [IsRich F] {x} (h : Below j i (ind T) x) (m : x.mean = rk T) {f : Mat κ κ} (l : T ≤ T.comap f) (t) : x t ≤ (x t).comap f := by
  let s : Mat κ (Bool × κ) := .tuple (cond · f 1)
  have e {L : Lin} (X : L.Sub κ) : (Lin.Sub.pi fun _ => X).comap s = X ⊓ X.comap f := by ext; simp [s]
  let z := (piFlag fun _ => x).map (restrict s (.pull (false, ·)) (by simp [s]))
  have k := (h.const Bool).comap (y' := ind T) (x' := z) s (fun t => by rw [piFlag_apply, e, ind_apply]; split_ifs <;> simp [l]) (fun _ => rfl) ⊤
  have : z = x := eq_of_le_of_mean_le (fun t => (e _).le.trans inf_le_left) (by simpa [m] using k)
  exact (this.ge t).trans ((e _).le.trans inf_le_right)

theorem Below.summand_le [IsRich F] {x} (h : Below j i (ind T) x) (m : x.mean = rk T) {X : Ω.Sub ι} {Y : Ω.Sub μ} (r : Summand X T) (r' : Summand Y T) {f}
    (l : X ≤ Y.comap f) (t) : (x t).comap r.s ≤ ((x t).comap r'.s).comap f := fun v k => by
  simpa [r.inv] using h.le_comap m (f := (r'.s.comp f).comp r.p) (fun v k => by simpa using r'.le (l (r.ge k))) t k

theorem Below.summand {x} (h : Below j i (ind T) x) (m : x.mean = rk T) {Y : Ω.Sub ι} (r : Summand Y T) :
    Below j i (ind Y) (x.map (summand r)) ∧ (x.map (summand r)).mean = rk Y := by
  have b : Below j i (ind Y) (x.map (DeFinettiTheory.summand r)) := by
    simpa [r.comap_eq] using h.comap (y' := (ind T).map (DeFinettiTheory.summand r)) (x' := x.map (DeFinettiTheory.summand r)) r.s (fun _ => rfl) fun _ => rfl
  refine ⟨b, le_antisymm ?_ (by simpa using b ⊤)⟩
  have le (X : M.Sub κ) : rk (X.comap r.s) ≤ rk (X.map r.p) := rk_mono fun v m => mem_map.2 ⟨_, m, r.inv v⟩
  have top := (le ⊤).antisymm (rk_mono (by simp))
  have := ((integrates_mean (x.map (DeFinettiTheory.summand r))).add (integrates_meanOn x (ker r.p))).le (integrates_mean x) fun t => by
    have := rk_exact r.p (⊤ : M.Sub κ); rw [← top, top_inf_eq, comap_top] at this
    rw [Flag.map_apply, restrict_apply]; split_ifs <;> linarith [le (x t), rk_exact r.p (x t)]
  have k := h (ker r.p); simp only [ker, Hom.map_comap, Lax.map_bot, meanOn_ind] at k this
  linarith [rk_exact r.p T, rk_mono (map_le_iff.2 r.ge)]

variable (Θ) in
def Reads {Y : Ω.Sub Unit} (r : Summand Y T) (x y : RankOneConstantFlag L) : Prop :=
  ∀ t, y t ≤ (pack Θ ((x t).pow κ)).comap r.s ∧ pack Θ ((x t).pow κ) ≤ (y t).comap r.p

namespace Reads
variable {Y : Ω.Sub Unit} {r : Summand Y T} {x y x' y' : RankOneConstantFlag L}

theorem eq (h : Reads Θ r x y) (t) : y t = (pack Θ ((x t).pow κ)).comap r.s := (h t).1.antisymm fun v m => by simpa [r.inv] using (h t).2 m

theorem refl (h : Packs Θ ⊤) (d : ∀ t, Indep Θ (x t)) : Reads Θ r x x := fun t => by
  simpa only [h.pack_pow (d t), pow_unit] using And.intro (pow_le_comap (x t) r.s) (pow_le_comap (x t) r.p)

protected theorem img (h : Reads Θ r x y) (φ : Emb L M) : Reads (φ Θ) r (img φ x) (img φ y) := fun t => by simpa using (h t).imp φ.mono φ.mono

theorem add [Complete L] [Nonempty κ] (p : Packs Θ ⊤) (h : Reads Θ r x y) (k : Reads Θ r x' y') : Reads Θ r (x + x') (y + y') := fun t => by
  have sc : (spread p).Scales (Nat.card κ) := ⟨by exact_mod_cast Nat.card_pos, rk_spread p⟩
  rw [← spread_apply p, ← Flag.map_apply, sc.map_add fun a b => by simp [← p.pack_inf, pow_inf]]
  exact ⟨add_le_comap (h · |>.1) (k · |>.1) t, add_le_comap (h · |>.2) (k · |>.2) t⟩

end Reads

theorem Below.reads [IsRich F] {Θ : F.Sub (κ ⊕ κ)} (p : Packs Θ ⊤) {Y : α → Ω.Sub Unit} {r : ∀ a, Summand (Y a) T} {y y' : α → RankOneConstantFlag Ω} {x x' : α → RankOneConstantFlag M}
    (h : Below j i (piFlag y) (piFlag x)) (k : ∀ a, Reads (j Θ) (r a) (y a) (y' a)) (k' : ∀ a, Reads (i Θ) (r a) (x a) (x' a)) :
    Below j i (piFlag y') (piFlag x') := by
  let Ψ {L : Lin} (Θ : L.Sub (κ ⊕ κ)) : L.Sub (κ × α × Unit ⊕ α × Unit) :=
    inter fun a => Θ.comap (.pair (.pull fun l => .inl (l, a, ())) ((r a).s.comp (.pull fun u => .inr (a, u))))
  have e {L : Lin} {Θ : L.Sub (κ ⊕ κ)} {v u} : (Ψ Θ).Rel v u ↔ ∀ a, Sum.elim (fun l => v (l, a, ())) ((r a).s.app fun l => u (a, l)) ∈ Θ := by
    simp [Ψ, Lin.Sub.Rel]
  have key {L : Lin} [Tensor L] (σ : SitedFieldEmbedding F L) {x x' : α → RankOneConstantFlag L} (k : ∀ a, Reads (σ Θ) (r a) (x a) (x' a)) (t) :
      piFlag x' t = (σ (Ψ Θ)).relImage (piFlag (fun _ => piFlag x) t) := by
    ext u
    simp only [show σ (Ψ Θ) = Ψ (σ Θ) by simp [Ψ], piFlag_apply, Lin.Sub.mem_pi, (k _).eq, mem_comap, mem_pack, mem_pow, mem_relImage, e]
    exact ⟨fun h => by choose v m q using h; exact ⟨fun p => v p.2.1 p.1, fun _ _ => m .., q⟩, fun ⟨v, m, q⟩ a => ⟨_, (m · a), q a⟩⟩
  refine (h.const κ).relImage (bot_unique fun v m => mem_bot.2 (funext fun l => ?_)) (key j k) (key i k')
  exact congrFun ((p.zero_iff (e.1 (mem_comap_inl.1 m) l.2.1)).2 (map_zero _)) l.1

variable [Complete L] [Complete Ω] [Complete M]

def mixed (P : Spins) (y x : RankOneConstantFlag L) (n : ℕ) : ℕ → RankOneConstantFlag L
  | 0 => 0
  | d + 1 => mixed P y x n d + img (P.copy d) (if d < n then y else x)

theorem mixed_zero (y x : RankOneConstantFlag L) (d) : mixed P y x 0 d = copySum P x d := by induction d <;> simp [mixed, copySum, *]

theorem mixed_of_le (y x : RankOneConstantFlag L) {n d} (l : d ≤ n) : mixed P y x n d = copySum P y d := by induction d <;> grind [mixed, copySum]

theorem Reads.mixed [Nonempty κ] {Y : Ω.Sub Unit} {r : Summand Y T} {x y : RankOneConstantFlag L} (h : Reads Θ r x y) (p : Packs Θ ⊤) (o : On (P.sites {0}) Θ)
    (ox : ∀ t, On (P.sites {0}) (x t)) (n d) : Reads (P.copy n Θ) r (mixed P y x n d) (mixed P y x (n + 1) d) := by
  replace p := packs_top p (P.copy n)
  have oy t : On (P.sites {0}) (y t) := h.eq t ▸ Class.comap _ (Class.pack _ o (Class.pow _ (ox t)))
  induction d with
  | zero => exact .refl p fun t => P.indep (B := ∅) (P.on_copy o n) ((isLat_class _).zero t)
  | succ d ih =>
    refine ih.add p ?_
    obtain rfl | ne := eq_or_ne d n
    · simpa using h.img (P.copy d)
    simp only [show d < n + 1 ↔ d < n by omega]
    exact .refl p fun t => P.indep (P.on_copy o n) (P.on_copy (by split_ifs <;> simp only [ox, oy]) d) (by simp [ne.symm])

def Varies (x : GaussianFoundations.Flag (L.Sub ι)) (r : ℝ) : Prop := ∀ s t, s + r < t → x s = ⊤ ∨ x t = ⊥

variable (j i) in
structure Single (G : SubField M) (Y : Ω.Sub Unit) (x : RankOneConstantFlag M) : Prop where
  mem (t) : G (x t)
  mean : x.mean = rk Y
  varies : Varies x 1
  passes : Passes j i (fun _ : Unit => Y) fun _ => x

theorem Single.below {G Y x} (h : Single j i G Y x) (o : On (P.sites {0}) Y) (o' : ∀ t, On (P.sites {0}) (x t)) (d) :
    Below j i (copySum P (ind Y) d) (copySum P x d) := (h.passes P (fun _ => o) (fun _ => o') d).of_const

theorem Single.exists_unpacked [IsRich F] [Nonempty κ] {G : SubField M} {Φ : F.Sub (κ ⊕ Unit)} {y} (h : Single j i G (pack (j Φ) T) y) (p : IsPacking Φ)
    (g : G (i Φ)) (d : Indep T (j Φ)) : ∃ x : GaussianFoundations.Flag (M.Sub κ), (∀ t, G (x t)) ∧ x.mean = rk T ∧ Varies x 1 ∧ Below j i (ind T) x ∧
      ∀ {α : Type} [Finite α] {Y : α → Ω.Sub Unit} (r : ∀ a, Summand (Y a) T), Passes j i Y fun a => x.map (summand (r a)) := by
  obtain ⟨Θ, p, cl, e⟩ := exists_spread (j := j) p
  replace e := e T d; generalize pack (j Φ) T = X at h e
  have pj := packs_top p j.toEmb; have pi := packs_top p i.toEmb
  obtain ⟨S, s, oy⟩ := exists_sites ![y]; obtain ⟨U, u, ox⟩ := exists_on X; obtain ⟨V, v, o⟩ := exists_on Θ
  obtain ⟨P, q, -⟩ := exists_spins ((s.union u).union v) Set.countable_empty
  replace o : On (P.sites {0}) Θ := q ▸ On.inr o
  replace ox : On (P.sites {0}) X := q ▸ On.inl (On.inr ox)
  replace oy t : On (P.sites {0}) (y t) := q ▸ On.inl (On.inl (oy 0 t))
  have et : (ind X).map (spread pj) = ind T := by simp [e]
  have mean : (y.map (spread pi)).mean = rk T := by
    rw [Map.Scales.mean ⟨by exact_mod_cast Nat.card_pos, rk_spread pi⟩, h.mean, ← e, rk_spread pj]
  have below : Below j i (ind T) (y.map (spread pi)) := by
    have b : Below j i (ind X) y := by convert h.below ox oy 1 using 1 <;> ext1 <;> simp [copySum]
    exact et ▸ ((b.const κ).comap (y' := (ind X).map (Nullstellensatz.DeFinettiTheory.powMap κ)) (x' := y.map (Nullstellensatz.DeFinettiTheory.powMap κ)) (.pull Prod.fst)
      (fun _ => by ext; simp [-map_ind]) fun _ => by ext; simp).relImage (Ψ := Θ) p.comap_inl (fun _ => Remote.pack_eq_relImage ..) fun _ => Remote.pack_eq_relImage ..
  refine ⟨_, fun t => G.pack (cl (G.preimage i).toClass g) (G.pow (h.mem t)), mean, fun s t l => ?_, below, fun {α _ Y} r => ?_⟩
  · obtain k | k := h.varies s t l <;> simp [k, pi.pack_top, pi.pack_bot]
  have k a : Reads (j Θ) (r a) (ind X) (ind (Y a)) := fun t => by
    rw [← spread_apply pj, ← Flag.map_apply, et, ind_apply, ind_apply]; split_ifs <;> simp [(r a).le, (r a).ge]
  have k' a : Reads (i Θ) (r a) y ((y.map (spread pi)).map (summand (r a))) := fun t => ⟨le_rfl, fun v m => by
    simpa using below.le_comap mean (f := (r a).s.comp (r a).p) (fun v m => by simpa using (r a).le ((r a).ge m)) t m⟩
  refine .intro (P := P) (fun a => (r a).comap_eq ▸ Class.comap _ (e ▸ Class.pack _ (j.on o) (Class.pow _ ox)))
    (fun a t => Class.comap _ (Class.pack _ (i.on o) (Class.pow _ (oy t)))) fun d => ?_
  suffices ∀ n, Below j i (piFlag fun a => mixed P (ind (Y a)) (ind X) n d) (piFlag fun a => mixed P ((y.map (spread pi)).map (summand (r a))) y n d) by
    simpa only [mixed_of_le _ _ le_rfl] using this d
  intro n
  induction n with
  | zero => simpa only [mixed_zero] using (h.below ox oy d).const α
  | succ n ih =>
    refine ih.reads (r := r) (packs_top p (P.copy n)) (fun a => ?_) fun a => ?_ <;> rw [SitedFieldEmbedding.map_perm]
    exacts [(k a).mixed pj (j.on o) ((isLat_class _).ind ox) n d, (k' a).mixed pi (i.on o) oy n d]

end RankTwoForms.Algebraicity₂.DeFinettiTheory
