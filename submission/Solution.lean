import Mathlib

open scoped BigOperators

namespace FermiPolaron

/-- Labels for plane waves whose lattice momenta are in the cube {-1,0,1}^3. -/
abbrev Mode := Fin 3 → Fin 3

def momentum (p : Mode) (axis : Fin 3) : ℤ :=
  ((p axis).val : ℤ) - 1

def normSq (p : Mode) : ℤ :=
  ∑ axis, momentum p axis ^ 2

/-- Fock basis convention. The first Cartesian component is the least significant trit. -/
def modeIndex (p : Mode) : ℕ :=
  (p 0).val + 3 * (p 1).val + 9 * (p 2).val

def fermiSea : Finset Mode :=
  Finset.univ.filter fun p => normSq p ≤ 1

/-- The impurity momentum is minus the sum of the occupied majority momenta. -/
def kineticEnergy (occupied : Finset Mode) : ℤ :=
  (∑ p ∈ occupied, normSq p) - (∑ p ∈ fermiSea, normSq p) +
    ∑ axis : Fin 3, (∑ p ∈ occupied, momentum p axis) ^ 2

/-- In units of E_F, with the discrete unitarity counterterm omitting zero momentum. -/
noncomputable def contact : ℝ := -3 / 22

def exchangeSign (occupied : Finset Mode) (p q : Mode) : ℝ :=
  (-1 : ℝ) ^ (occupied.filter fun j =>
    min (modeIndex p) (modeIndex q) < modeIndex j ∧
      modeIndex j < max (modeIndex p) (modeIndex q)).card

/-- Entry from source S to target T of the common P = 0 contact Hamiltonian. -/
noncomputable def hamiltonian (T S : Finset Mode) : ℝ :=
  if T = S then
    (kineticEnergy S : ℝ) + contact * (S.card : ℝ)
  else
    contact * ∑ p ∈ S \ T, ∑ q ∈ T \ S,
      if insert q (S.erase p) = T then exchangeSign S p q else 0

/-- At most n occupied majority modes lie outside the reference Fermi sea. -/
def Truncation (n : ℕ) :=
  {S : Finset Mode // S.card = fermiSea.card ∧ (S \ fermiSea).card ≤ n}
  deriving Fintype

abbrev TrialVector (n : ℕ) := Truncation n → ℝ

def IsNormalized {n : ℕ} (ψ : TrialVector n) : Prop :=
  ∑ S, ψ S ^ 2 = 1

noncomputable def rayleighForm {n : ℕ} (ψ : TrialVector n) : ℝ :=
  ∑ T, ∑ S, ψ T * hamiltonian T.val S.val * ψ S

noncomputable def truncationEnergy (n : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : TrialVector n, IsNormalized ψ ∧ rayleighForm ψ = e}

/-- The lower endpoint controls every vector; the upper endpoint requires a trial vector. -/
def RayleighBounds (n : ℕ) (lower upper : ℝ) : Prop :=
  (∀ ψ : TrialVector n, IsNormalized ψ → lower ≤ rayleighForm ψ) ∧
    (∃ ψ : TrialVector n, IsNormalized ψ ∧ rayleighForm ψ ≤ upper)

end FermiPolaron

open FermiPolaron

namespace FermiPolaronProof

/-! ### Section 0: Basic constants, `modeIndex` equivalence, and fast `fermiSea` lemmas -/

noncomputable def c0 : ℝ := 3 / 22

lemma contact_eq_neg_c0 : contact = -c0 := by
  unfold contact c0; ring

lemma modeIndex_lt (p : Mode) : modeIndex p < 27 := by
  unfold modeIndex
  have := (p 0).isLt; have := (p 1).isLt; have := (p 2).isLt; omega

lemma modeIndex_injective : Function.Injective modeIndex := by
  intro a b h
  funext i
  unfold modeIndex at h
  have ha0 : (a 0).val < 3 := (a 0).isLt
  have ha1 : (a 1).val < 3 := (a 1).isLt
  have ha2 : (a 2).val < 3 := (a 2).isLt
  have hb0 : (b 0).val < 3 := (b 0).isLt
  have hb1 : (b 1).val < 3 := (b 1).isLt
  have hb2 : (b 2).val < 3 := (b 2).isLt
  fin_cases i
  · apply Fin.ext; dsimp; omega
  · apply Fin.ext; dsimp; omega
  · apply Fin.ext; dsimp; omega

def modeOfNat (k : ℕ) : Mode := fun i =>
  match i.val with
  | 0 => ⟨k % 3, Nat.mod_lt _ (by omega)⟩
  | 1 => ⟨(k / 3) % 3, Nat.mod_lt _ (by omega)⟩
  | _ => ⟨(k / 9) % 3, Nat.mod_lt _ (by omega)⟩

lemma modeIndex_modeOfNat {k : ℕ} (hk : k < 27) : modeIndex (modeOfNat k) = k := by
  unfold modeIndex modeOfNat
  change k % 3 + 3 * ((k / 3) % 3) + 9 * ((k / 9) % 3) = k
  omega

lemma modeOfNat_modeIndex (p : Mode) : modeOfNat (modeIndex p) = p := by
  apply modeIndex_injective
  exact modeIndex_modeOfNat (modeIndex_lt p)

def modeOfList (xs : List ℕ) : Finset Mode := (xs.map modeOfNat).toFinset

def s0Nats : List ℕ := [4, 10, 12, 13, 14, 16, 22]
def outNats : List ℕ := [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26]

lemma normSq_expand (p : Mode) :
    normSq p = momentum p 0 ^ 2 + momentum p 1 ^ 2 + momentum p 2 ^ 2 := by
  unfold normSq; rw [Fin.sum_univ_three]

lemma mem_fermiSea_iff_modeIndex (p : Mode) :
    p ∈ fermiSea ↔ modeIndex p ∈ s0Nats := by
  have hk : modeIndex p < 27 := modeIndex_lt p
  rw [← modeOfNat_modeIndex p]
  simp only [fermiSea, Finset.mem_filter, Finset.mem_univ, true_and, normSq_expand, momentum,
    modeIndex_modeOfNat hk]
  generalize modeIndex p = k at hk ⊢
  interval_cases k <;> norm_num [modeOfNat, s0Nats]

lemma fermiSea_eq_ofList : fermiSea = modeOfList s0Nats := by
  ext p
  rw [mem_fermiSea_iff_modeIndex]
  simp only [modeOfList, List.mem_toFinset, List.mem_map]
  constructor
  · intro h; exact ⟨modeIndex p, h, modeOfNat_modeIndex p⟩
  · rintro ⟨k, hk, rfl⟩
    have hlt : k < 27 := by simp [s0Nats] at hk; omega
    rwa [modeIndex_modeOfNat hlt]

lemma modeOfNat_injOn : ∀ {a b : ℕ}, a < 27 → b < 27 → modeOfNat a = modeOfNat b → a = b := by
  intro a b ha hb h
  have := congrArg modeIndex h
  rwa [modeIndex_modeOfNat ha, modeIndex_modeOfNat hb] at this

lemma card_modeOfList {xs : List ℕ} (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < 27) :
    (modeOfList xs).card = xs.length := by
  unfold modeOfList
  have hnd2 : (xs.map modeOfNat).Nodup :=
    hnd.map_on (fun a ha b hb he => modeOfNat_injOn (hlt a ha) (hlt b hb) he)
  rw [List.toFinset_card_of_nodup hnd2, List.length_map]

lemma sum_modeOfList {α : Type*} [AddCommMonoid α] {xs : List ℕ} (f : Mode → α)
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < 27) :
    ∑ p ∈ modeOfList xs, f p = (xs.map (fun k => f (modeOfNat k))).sum := by
  unfold modeOfList
  have hnd2 : (xs.map modeOfNat).Nodup :=
    hnd.map_on (fun a ha b hb he => modeOfNat_injOn (hlt a ha) (hlt b hb) he)
  rw [List.sum_toFinset _ hnd2, List.map_map]
  rfl

lemma fermiSea_card : fermiSea.card = 7 := by
  rw [fermiSea_eq_ofList, card_modeOfList (by decide) (by decide)]
  rfl

lemma fermiSea_normSq_sum : ∑ p ∈ fermiSea, normSq p = 6 := by
  rw [fermiSea_eq_ofList, sum_modeOfList _ (by decide) (by decide)]
  norm_num [s0Nats, normSq_expand, momentum, modeOfNat]

lemma mem_fermiSea_iff_not_outNats (p : Mode) :
    p ∉ fermiSea ↔ modeIndex p ∈ outNats := by
  rw [mem_fermiSea_iff_modeIndex]
  have hk : modeIndex p < 27 := modeIndex_lt p
  generalize modeIndex p = k at hk ⊢
  interval_cases k <;> decide

lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h,
    pow_add, pow_add, pow_mul, pow_mul]
  norm_num

/-! ### Section 1: Exact `H = K - c0 * Aᵀ A` factorization and CAR identity -/

def removeSign (S : Finset Mode) (p : Mode) : ℝ :=
  (-1 : ℝ) ^ (S.filter fun j => modeIndex j < modeIndex p).card

lemma removeSign_sq (S : Finset Mode) (p : Mode) : removeSign S p ^ 2 = 1 := by
  unfold removeSign
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma removeSign_erase_eq {S : Finset Mode} {p q : Mode}
    (hp : p ∈ S) (hq : q ∉ S) :
    exchangeSign S p q = removeSign S p * removeSign (insert q (S.erase p)) q := by
  unfold exchangeSign removeSign
  rw [← pow_add]
  apply neg_one_pow_eq_of_mod_two
  set R : Finset Mode := S.erase p
  have hpq : p ≠ q := fun h => hq (h ▸ hp)
  have hidx_ne : modeIndex p ≠ modeIndex q := fun h => hpq (modeIndex_injective h)
  have hSp : S.filter (fun j => modeIndex j < modeIndex p) =
      R.filter (fun j => modeIndex j < modeIndex p) := by
    ext j; simp only [R, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hj, hlt⟩; exact ⟨⟨fun h => by subst h; exact lt_irrefl _ hlt, hj⟩, hlt⟩
    · rintro ⟨⟨_, hj⟩, hlt⟩; exact ⟨hj, hlt⟩
  have hTq : (insert q R).filter (fun j => modeIndex j < modeIndex q) =
      R.filter (fun j => modeIndex j < modeIndex q) := by
    ext j; simp only [R, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hj, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨hj, hlt⟩
    · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩
  have hmid : S.filter (fun j => min (modeIndex p) (modeIndex q) < modeIndex j ∧
        modeIndex j < max (modeIndex p) (modeIndex q)) =
      R.filter (fun j => min (modeIndex p) (modeIndex q) < modeIndex j ∧
        modeIndex j < max (modeIndex p) (modeIndex q)) := by
    ext j; simp only [R, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hj, h1, h2⟩
      refine ⟨⟨fun h => by subst h; simp only [min_lt_iff, lt_max_iff] at h1 h2; omega, hj⟩, h1, h2⟩
    · rintro ⟨⟨_, hj⟩, h1, h2⟩; exact ⟨hj, h1, h2⟩
  rw [hSp, hTq, hmid]
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · have hmin : min (modeIndex p) (modeIndex q) = modeIndex p := min_eq_left hlt.le
    have hmax : max (modeIndex p) (modeIndex q) = modeIndex q := max_eq_right hlt.le
    rw [hmin, hmax]
    have hsub : R.filter (fun j => modeIndex j < modeIndex p) ⊆
        R.filter (fun j => modeIndex j < modeIndex q) := by
      intro j hj; simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_trans hj.2 hlt⟩
    have hdiff : R.filter (fun j => modeIndex j < modeIndex q) \
        R.filter (fun j => modeIndex j < modeIndex p) =
        R.filter (fun j => modeIndex p < modeIndex j ∧ modeIndex j < modeIndex q) := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hj, hq'⟩, hnp⟩
        have hnp' : ¬ modeIndex j < modeIndex p := fun h => hnp ⟨hj, h⟩
        have hjp : modeIndex j ≠ modeIndex p := fun h => by
          have hje : j = p := modeIndex_injective h
          have hp_er : p ∈ S.erase p := by change j ∈ S.erase p at hj; rwa [hje] at hj
          exact (Finset.notMem_erase p S) hp_er
        exact ⟨hj, by omega, hq'⟩
      · rintro ⟨hj, hp', hq'⟩; exact ⟨⟨hj, hq'⟩, fun h => by omega⟩
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [hdiff] at hcard; omega
  · have hmin : min (modeIndex p) (modeIndex q) = modeIndex q := min_eq_right hgt.le
    have hmax : max (modeIndex p) (modeIndex q) = modeIndex p := max_eq_left hgt.le
    rw [hmin, hmax]
    have hsub : R.filter (fun j => modeIndex j < modeIndex q) ⊆
        R.filter (fun j => modeIndex j < modeIndex p) := by
      intro j hj; simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_trans hj.2 hgt⟩
    have hdiff : R.filter (fun j => modeIndex j < modeIndex p) \
        R.filter (fun j => modeIndex j < modeIndex q) =
        R.filter (fun j => modeIndex q < modeIndex j ∧ modeIndex j < modeIndex p) := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hj, hp'⟩, hnq⟩
        have hnq' : ¬ modeIndex j < modeIndex q := fun h => hnq ⟨hj, h⟩
        have hjq : modeIndex j ≠ modeIndex q := fun h => by
          have := modeIndex_injective h; subst this; exact hq (Finset.mem_of_mem_erase hj)
        exact ⟨hj, by omega, hp'⟩
      · rintro ⟨hj, hq', hp'⟩; exact ⟨⟨hj, hp'⟩, fun h => by omega⟩
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [hdiff] at hcard; omega

lemma removeSign_insert_eq_neg {S T : Finset Mode} {p q : Mode}
    (hp : p ∈ S) (hq : q ∉ S) (hT : T = insert q (S.erase p)) :
    removeSign (insert q S) p * removeSign (insert q S) q =
      -(removeSign S p * removeSign T q) := by
  subst hT
  unfold removeSign
  rw [← pow_add, ← pow_add]
  have hpq : p ≠ q := fun h => hq (h ▸ hp)
  have hidx_ne : modeIndex p ≠ modeIndex q := fun h => hpq (modeIndex_injective h)
  have hmul : ∀ a b : ℕ, (a % 2 + 1) % 2 = b % 2 → (-1 : ℝ) ^ a = -((-1 : ℝ) ^ b) := by
    intro a b h
    have : (-1 : ℝ) ^ (a + 1) = (-1 : ℝ) ^ b := neg_one_pow_eq_of_mod_two (by omega)
    rw [pow_succ] at this; linarith
  apply hmul
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · have h1 : (insert q S).filter (fun j => modeIndex j < modeIndex p) =
        S.filter (fun j => modeIndex j < modeIndex p) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hltj⟩
        · exact absurd hltj (by omega)
        · exact ⟨hj, hltj⟩
      · rintro ⟨hj, hltj⟩; exact ⟨Or.inr hj, hltj⟩
    have h2 : (insert q S).filter (fun j => modeIndex j < modeIndex q) =
        insert p ((insert q (S.erase p)).filter (fun j => modeIndex j < modeIndex q)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | hj, hltj⟩
        · exact absurd hltj (lt_irrefl _)
        · by_cases hjp : j = p
          · left; exact hjp
          · right; exact ⟨Or.inr ⟨hjp, hj⟩, hltj⟩
      · rintro (rfl | ⟨rfl | ⟨_, hj⟩, hltj⟩)
        · exact ⟨Or.inr hp, hlt⟩
        · exact absurd hltj (lt_irrefl _)
        · exact ⟨Or.inr hj, hltj⟩
    have hnp : p ∉ (insert q (S.erase p)).filter (fun j => modeIndex j < modeIndex q) := by
      simp [hpq]
    rw [h1, h2, Finset.card_insert_of_notMem hnp]; omega
  · have h1 : (insert q S).filter (fun j => modeIndex j < modeIndex p) =
        insert q (S.filter (fun j => modeIndex j < modeIndex p)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hltj⟩
        · left; rfl
        · right; exact ⟨hj, hltj⟩
      · rintro (rfl | ⟨hj, hltj⟩)
        · exact ⟨Or.inl rfl, hgt⟩
        · exact ⟨Or.inr hj, hltj⟩
    have hnq : q ∉ S.filter (fun j => modeIndex j < modeIndex p) := by simp [hq]
    have h2 : (insert q S).filter (fun j => modeIndex j < modeIndex q) =
        (insert q (S.erase p)).filter (fun j => modeIndex j < modeIndex q) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | hj, hltj⟩
        · exact absurd hltj (lt_irrefl _)
        · exact ⟨Or.inr ⟨fun hjp => by subst hjp; omega, hj⟩, hltj⟩
      · rintro ⟨rfl | ⟨_, hj⟩, hltj⟩
        · exact absurd hltj (lt_irrefl _)
        · exact ⟨Or.inr hj, hltj⟩
    rw [h1, h2, Finset.card_insert_of_notMem hnq]; omega

noncomputable def annihilate {n : ℕ} (ψ : TrialVector n) (R : Finset Mode) : ℝ :=
  ∑ S : Truncation n, ∑ p ∈ S.val, if S.val.erase p = R then removeSign S.val p * ψ S else 0

lemma annihilate_inner_sum {n : ℕ} [DecidableEq (Truncation n)] (T S : Truncation n) :
    ∑ R : Finset Mode,
      (∑ p ∈ T.val, if T.val.erase p = R then removeSign T.val p else 0) *
      (∑ q ∈ S.val, if S.val.erase q = R then removeSign S.val q else 0) =
    if T = S then (S.val.card : ℝ)
    else ∑ p ∈ S.val \ T.val, ∑ q ∈ T.val \ S.val,
      if insert q (S.val.erase p) = T.val then exchangeSign S.val p q else 0 := by
  have h1 : ∀ R : Finset Mode,
      (∑ p ∈ T.val, if T.val.erase p = R then removeSign T.val p else 0) *
      (∑ q ∈ S.val, if S.val.erase q = R then removeSign S.val q else 0) =
      ∑ p ∈ S.val, ∑ q ∈ T.val,
        if S.val.erase p = R ∧ T.val.erase q = R then removeSign S.val p * removeSign T.val q else 0 := by
    intro R
    rw [Finset.sum_mul, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    split_ifs <;> simp_all [mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∑ p ∈ S.val, ∑ R : Finset Mode, ∑ q ∈ T.val,
        (if S.val.erase p = R ∧ T.val.erase q = R then removeSign S.val p * removeSign T.val q else 0) =
      ∑ p ∈ S.val, ∑ q ∈ T.val,
        if S.val.erase p = T.val.erase q then removeSign S.val p * removeSign T.val q else 0 := by
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    have : (∑ R : Finset Mode,
        if S.val.erase p = R ∧ T.val.erase q = R then removeSign S.val p * removeSign T.val q else 0) =
        ∑ R : Finset Mode,
          if R = S.val.erase p then
            (if S.val.erase p = T.val.erase q then removeSign S.val p * removeSign T.val q else 0)
          else 0 := by
      apply Finset.sum_congr rfl; intro R _
      by_cases hR : R = S.val.erase p
      · subst hR; simp [eq_comm]
      · have hne : S.val.erase p ≠ R := Ne.symm hR; simp [hR, hne]
    rw [this, Finset.sum_ite_eq']; simp
  rw [h2]
  by_cases hTS : T = S
  · subst hTS; simp only [ite_true]
    have hdiag : ∀ p ∈ T.val,
        (∑ q ∈ T.val, if T.val.erase p = T.val.erase q then removeSign T.val p * removeSign T.val q else 0) = 1 := by
      intro p hp
      have heq : ∀ q ∈ T.val, (T.val.erase p = T.val.erase q) ↔ (q = p) := by
        intro q hq; constructor
        · intro h; by_contra hqp
          have hmem : q ∈ T.val.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
          rw [h] at hmem; exact (Finset.notMem_erase q T.val) hmem
        · intro h; subst h; rfl
      trans (∑ q ∈ T.val, if q = p then removeSign T.val p * removeSign T.val q else 0)
      · apply Finset.sum_congr rfl; intro q hq; simp [heq q hq]
      · rw [Finset.sum_ite_eq']; simp [hp, ← sq, removeSign_sq]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_one]
  · simp only [hTS, ite_false]
    have hval_ne : T.val ≠ S.val := fun h => hTS (Subtype.ext h)
    have hterm : ∀ p ∈ S.val, ∀ q ∈ T.val,
        (if S.val.erase p = T.val.erase q then removeSign S.val p * removeSign T.val q else 0) =
        (if p ∈ S.val \ T.val ∧ q ∈ T.val \ S.val ∧ insert q (S.val.erase p) = T.val
          then exchangeSign S.val p q else 0) := by
      intro p hp q hq
      by_cases h : S.val.erase p = T.val.erase q
      · have hp_notT : p ∉ T.val := by
          intro hpT
          by_cases hqp : p = q
          · subst hqp
            have := congrArg (insert p) h
            rw [Finset.insert_erase hp, Finset.insert_erase hpT] at this
            exact hval_ne this.symm
          · have hmem : p ∈ T.val.erase q := Finset.mem_erase.mpr ⟨hqp, hpT⟩
            rw [← h] at hmem; exact (Finset.notMem_erase p S.val) hmem
        have hq_notS : q ∉ S.val := by
          intro hqS
          have hqp : q ≠ p := fun heq => hp_notT (heq ▸ hq)
          have hmem : q ∈ S.val.erase p := Finset.mem_erase.mpr ⟨hqp, hqS⟩
          rw [h] at hmem; exact (Finset.notMem_erase q T.val) hmem
        have hins : insert q (S.val.erase p) = T.val := by rw [h, Finset.insert_erase hq]
        simp only [h, ite_true, Finset.mem_sdiff, hp, hp_notT, not_false_eq_true, and_self,
          hq, hq_notS, true_and]
        rw [ite_eq_left (Finset.insert_erase hq), removeSign_erase_eq hp hq_notS, hins]
      · have hnot : ¬ (p ∈ S.val \ T.val ∧ q ∈ T.val \ S.val ∧ insert q (S.val.erase p) = T.val) := by
          rintro ⟨_, hqTS, hins⟩
          have hq_notS : q ∉ S.val := (Finset.mem_sdiff.mp hqTS).2
          have hq_notE : q ∉ S.val.erase p := fun hm => hq_notS (Finset.mem_of_mem_erase hm)
          apply h; rw [← hins, Finset.erase_insert hq_notE]
        rw [ite_eq_right h, ite_eq_right hnot]
    rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (hterm p hp))]
    rw [← Finset.sum_subset Finset.sdiff_subset]
    · apply Finset.sum_congr rfl; intro p hp
      rw [← Finset.sum_subset Finset.sdiff_subset]
      · apply Finset.sum_congr rfl; intro q hq; simp [hp, hq]
      · intro q _ hq; simp [hq]
    · intro p _ hp; simp [hp]

lemma rayleighForm_eq_kinetic_sub_annihilate {n : ℕ} (ψ : TrialVector n) :
    rayleighForm ψ =
      (∑ S : Truncation n, (kineticEnergy S.val : ℝ) * ψ S ^ 2) -
        c0 * ∑ R : Finset Mode, annihilate ψ R ^ 2 := by
  have : DecidableEq (Truncation n) := Classical.decEq _
  have hsum_ann : ∑ R : Finset Mode, annihilate ψ R ^ 2 =
      ∑ T : Truncation n, ∑ S : Truncation n,
        ψ T * (∑ R : Finset Mode,
          (∑ p ∈ T.val, if T.val.erase p = R then removeSign T.val p else 0) *
          (∑ q ∈ S.val, if S.val.erase q = R then removeSign S.val q else 0)) * ψ S := by
    have hrew : ∀ R : Finset Mode, annihilate ψ R =
        ∑ T : Truncation n, ψ T * (∑ p ∈ T.val, if T.val.erase p = R then removeSign T.val p else 0) := by
      intro R; unfold annihilate
      apply Finset.sum_congr rfl; intro T _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
      split_ifs <;> ring
    simp_rw [hrew, sq]
    calc ∑ R : Finset Mode,
            (∑ T : Truncation n, ψ T * ∑ p ∈ T.val, if T.val.erase p = R then removeSign T.val p else 0) *
            (∑ S : Truncation n, ψ S * ∑ q ∈ S.val, if S.val.erase q = R then removeSign S.val q else 0)
        = ∑ R : Finset Mode, ∑ T : Truncation n, ∑ S : Truncation n,
            ψ T * ((∑ p ∈ T.val, if T.val.erase p = R then removeSign T.val p else 0) *
                   (∑ q ∈ S.val, if S.val.erase q = R then removeSign S.val q else 0)) * ψ S := by
          apply Finset.sum_congr rfl; intro R _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro T _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
      _ = ∑ T : Truncation n, ∑ S : Truncation n, ∑ R : Finset Mode,
            ψ T * ((∑ p ∈ T.val, if T.val.erase p = R then removeSign T.val p else 0) *
                   (∑ q ∈ S.val, if S.val.erase q = R then removeSign S.val q else 0)) * ψ S := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro T _; rw [Finset.sum_comm]
      _ = _ := by
          apply Finset.sum_congr rfl; intro T _
          apply Finset.sum_congr rfl; intro S _
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum_ann]
  simp_rw [annihilate_inner_sum]
  rw [Finset.mul_sum]
  unfold rayleighForm
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro T _
  have hkinT : (kineticEnergy T.val : ℝ) * ψ T ^ 2 =
      ∑ S : Truncation n, if T = S then ψ T * (kineticEnergy S.val : ℝ) * ψ S else 0 := by
    rw [Finset.sum_ite_eq]; simp; ring
  rw [hkinT, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro S _
  unfold hamiltonian
  rw [contact_eq_neg_c0]
  by_cases hTS : T = S
  · subst hTS; simp; ring
  · have hval : T.val ≠ S.val := fun h => hTS (Subtype.ext h)
    simp [hTS, hval]; ring

/-- Pure `k`-pair sector (`|S \ fermiSea| = k`). -/
def sector (n k : ℕ) : Finset (Truncation n) :=
  Finset.univ.filter fun S => (S.val \ fermiSea).card = k

def Rsector (k : ℕ) : Finset (Finset Mode) :=
  Finset.univ.filter fun R => R.card = 6 ∧ (R \ fermiSea).card = k

def Tsector (k : ℕ) : Finset (Finset Mode) :=
  Finset.univ.filter fun T => T.card = 8 ∧ (T \ fermiSea).card = k

noncomputable def createHole {n : ℕ} (k : ℕ) (ψ : TrialVector n) (T : Finset Mode) : ℝ :=
  ∑ S ∈ sector n k, ∑ p ∈ fermiSea,
    if insert p S.val = T ∧ p ∉ S.val then removeSign T p * ψ S else 0

lemma annihilate_Rsector_eq {n : ℕ} (ψ : TrialVector n) {R : Finset Mode}
    (hR : R ∈ Rsector n) :
    annihilate ψ R =
      ∑ S ∈ sector n n, ∑ p ∈ S.val,
        if S.val.erase p = R then removeSign S.val p * ψ S else 0 := by
  simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hR
  unfold annihilate
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  intro S _ hS
  apply Finset.sum_eq_zero; intro p hp
  split_ifs with he
  · exfalso; apply hS
    simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : (S.val \ fermiSea).card ≤ n := S.property.2
    have hsub : R \ fermiSea ⊆ S.val \ fermiSea := by
      rw [← he]; exact Finset.sdiff_subset_sdiff (Finset.erase_subset p S.val) (Finset.Subset.refl _)
    have hge : n ≤ (S.val \ fermiSea).card := by
      have hc := Finset.card_le_card hsub; rwa [hR.2] at hc
    omega
  · rfl

lemma car_hole_sector (n : ℕ) (ψ : TrialVector n) :
    (∑ R ∈ Rsector n, annihilate ψ R ^ 2) +
      (∑ T ∈ Tsector n, createHole n ψ T ^ 2) =
    7 * ∑ S ∈ sector n n, ψ S ^ 2 := by
  classical
  have hA : ∑ R ∈ Rsector n, annihilate ψ R ^ 2 =
      ∑ T ∈ sector n n, ∑ S ∈ sector n n, ψ T * ψ S *
        ∑ p ∈ T.val ∩ fermiSea, ∑ q ∈ S.val ∩ fermiSea,
          if T.val.erase p = S.val.erase q then removeSign T.val p * removeSign S.val q else 0 := by
    have hrew : ∀ R ∈ Rsector n, annihilate ψ R =
        ∑ T ∈ sector n n, ψ T * ∑ p ∈ T.val ∩ fermiSea,
          if T.val.erase p = R then removeSign T.val p else 0 := by
      intro R hR
      rw [annihilate_Rsector_eq ψ hR]
      simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hR
      apply Finset.sum_congr rfl; intro T hT
      simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [Finset.mul_sum, ← Finset.sum_subset Finset.inter_subset_left]
      · apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
      · intro p hp hpi
        have hp_out : p ∉ fermiSea := fun hf => hpi (Finset.mem_inter.mpr ⟨hp, hf⟩)
        split_ifs with he
        · exfalso
          have hmem : p ∈ T.val \ fermiSea := Finset.mem_sdiff.mpr ⟨hp, hp_out⟩
          have hsd : (T.val.erase p) \ fermiSea = (T.val \ fermiSea).erase p := by
            ext x; simp; tauto
          have hc : ((T.val.erase p) \ fermiSea).card = n - 1 := by
            rw [hsd, Finset.card_erase_of_mem hmem, hT]
          rw [he, hR.2] at hc
          have hpos : 0 < n := by rw [← hT]; exact Finset.card_pos.mpr ⟨p, hmem⟩
          omega
        · rfl
    calc ∑ R ∈ Rsector n, annihilate ψ R ^ 2
        = ∑ R ∈ Rsector n, ∑ T ∈ sector n n, ∑ S ∈ sector n n,
            ψ T * ψ S *
              ((∑ p ∈ T.val ∩ fermiSea, if T.val.erase p = R then removeSign T.val p else 0) *
               (∑ q ∈ S.val ∩ fermiSea, if S.val.erase q = R then removeSign S.val q else 0)) := by
          apply Finset.sum_congr rfl; intro R hR
          rw [hrew R hR, sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro T _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro S _
          ring
      _ = ∑ T ∈ sector n n, ∑ S ∈ sector n n, ψ T * ψ S *
            ∑ R ∈ Rsector n,
              (∑ p ∈ T.val ∩ fermiSea, if T.val.erase p = R then removeSign T.val p else 0) *
              (∑ q ∈ S.val ∩ fermiSea, if S.val.erase q = R then removeSign S.val q else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro T _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro S _
          rw [← Finset.mul_sum]
      _ = _ := by
          apply Finset.sum_congr rfl; intro T hT
          apply Finset.sum_congr rfl; intro S hS
          congr 1
          simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at hT hS
          have hTcard : T.val.card = 7 := T.property.1.trans fermiSea_card
          have hinner : ∀ R,
              (∑ p ∈ T.val ∩ fermiSea, if T.val.erase p = R then removeSign T.val p else 0) *
              (∑ q ∈ S.val ∩ fermiSea, if S.val.erase q = R then removeSign S.val q else 0) =
              ∑ p ∈ T.val ∩ fermiSea, ∑ q ∈ S.val ∩ fermiSea,
                if T.val.erase p = R ∧ S.val.erase q = R then removeSign T.val p * removeSign S.val q else 0 := by
            intro R; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _; split_ifs <;> simp_all
          simp_rw [hinner]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p hp
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q hq
          have hpT : p ∈ T.val := (Finset.mem_inter.mp hp).1
          have hpf : p ∈ fermiSea := (Finset.mem_inter.mp hp).2
          have hmemR : T.val.erase p ∈ Rsector n := by
            simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by rw [Finset.card_erase_of_mem hpT, hTcard], ?_⟩
            have hsd : (T.val.erase p) \ fermiSea = T.val \ fermiSea := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hxt⟩, hx⟩; exact ⟨hxt, hx⟩
              · rintro ⟨hxt, hx⟩; exact ⟨⟨fun h => hx (h ▸ hpf), hxt⟩, hx⟩
            rw [hsd, hT]
          trans ∑ R ∈ Rsector n,
              if R = T.val.erase p then
                (if T.val.erase p = S.val.erase q then removeSign T.val p * removeSign S.val q else 0)
              else 0
          · apply Finset.sum_congr rfl; intro R _
            by_cases hR : R = T.val.erase p
            · subst hR; simp [eq_comm]
            · have : T.val.erase p ≠ R := Ne.symm hR; simp [hR, this]
          · rw [Finset.sum_ite_eq']; simp [hmemR]
  have hB : ∑ T0 ∈ Tsector n, createHole n ψ T0 ^ 2 =
      ∑ T ∈ sector n n, ∑ S ∈ sector n n, ψ T * ψ S *
        ∑ p ∈ fermiSea \ S.val, ∑ q ∈ fermiSea \ T.val,
          if insert p S.val = insert q T.val
          then removeSign (insert p S.val) p * removeSign (insert q T.val) q else 0 := by
    have hrew : ∀ T0, createHole n ψ T0 =
        ∑ S ∈ sector n n, ψ S * ∑ p ∈ fermiSea \ S.val,
          if insert p S.val = T0 then removeSign T0 p else 0 := by
      intro T0; unfold createHole
      apply Finset.sum_congr rfl; intro S _
      rw [Finset.mul_sum]
      trans ∑ p ∈ fermiSea, if p ∉ S.val then (if insert p S.val = T0 then removeSign T0 p * ψ S else 0) else 0
      · apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp_all
      · rw [← Finset.sum_filter]
        have hf : fermiSea.filter (fun p => p ∉ S.val) = fermiSea \ S.val := by ext p; simp
        rw [hf]; apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
    calc ∑ T0 ∈ Tsector n, createHole n ψ T0 ^ 2
        = ∑ T0 ∈ Tsector n, ∑ T ∈ sector n n, ∑ S ∈ sector n n,
            ψ T * ψ S *
              ((∑ q ∈ fermiSea \ T.val, if insert q T.val = T0 then removeSign T0 q else 0) *
               (∑ p ∈ fermiSea \ S.val, if insert p S.val = T0 then removeSign T0 p else 0)) := by
          apply Finset.sum_congr rfl; intro T0 _
          rw [hrew T0, sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro T _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro S _
          ring
      _ = ∑ T ∈ sector n n, ∑ S ∈ sector n n, ψ T * ψ S *
            ∑ T0 ∈ Tsector n,
              (∑ q ∈ fermiSea \ T.val, if insert q T.val = T0 then removeSign T0 q else 0) *
              (∑ p ∈ fermiSea \ S.val, if insert p S.val = T0 then removeSign T0 p else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro T _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro S _
          rw [← Finset.mul_sum]
      _ = _ := by
          apply Finset.sum_congr rfl; intro T hT
          apply Finset.sum_congr rfl; intro S hS
          apply congrArg (fun x => ψ T * ψ S * x)
          simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at hT hS
          have hScard : S.val.card = 7 := S.property.1.trans fermiSea_card
          have hinner : ∀ T0,
              (∑ q ∈ fermiSea \ T.val, if insert q T.val = T0 then removeSign T0 q else 0) *
              (∑ p ∈ fermiSea \ S.val, if insert p S.val = T0 then removeSign T0 p else 0) =
              ∑ p ∈ fermiSea \ T.val, ∑ q ∈ fermiSea \ S.val,
                if insert q S.val = T0 ∧ insert p T.val = T0
                then removeSign (insert q S.val) q * removeSign (insert p T.val) p else 0 := by
            intro T0; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p _
            apply Finset.sum_congr rfl; intro q _
            by_cases h1 : insert p T.val = T0
            · by_cases h2 : insert q S.val = T0
              · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h2, h1⟩, h1, h2]; ring
              · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hc => h2 hc.1), mul_zero]
            · simp only [h1, ite_false, zero_mul, and_false]
          simp_rw [hinner]
          conv_rhs => rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q hq
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p hp
          have hpf : p ∈ fermiSea := (Finset.mem_sdiff.mp hp).1
          have hp_notS : p ∉ S.val := (Finset.mem_sdiff.mp hp).2
          have hmemT0 : insert p S.val ∈ Tsector n := by
            simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by rw [Finset.card_insert_of_notMem hp_notS, hScard], ?_⟩
            have hsd : (insert p S.val) \ fermiSea = S.val \ fermiSea := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxs, hx⟩
                · exact absurd hpf hx
                · exact ⟨hxs, hx⟩
              · rintro ⟨hxs, hx⟩; exact ⟨Or.inr hxs, hx⟩
            rw [hsd, hS]
          trans ∑ T0 ∈ Tsector n,
              if T0 = insert p S.val then
                (if insert p S.val = insert q T.val
                  then removeSign (insert p S.val) p * removeSign (insert q T.val) q else 0)
              else 0
          · apply Finset.sum_congr rfl; intro T0 _
            by_cases hT0 : T0 = insert p S.val
            · subst hT0; simp [eq_comm]
            · have : insert p S.val ≠ T0 := Ne.symm hT0; simp [hT0, this]
          · rw [Finset.sum_ite_eq']; simp [hmemT0]
  rw [hA, hB, ← Finset.sum_add_distrib]
  have hrhs : 7 * ∑ S ∈ sector n n, ψ S ^ 2 =
      ∑ T ∈ sector n n, ∑ S ∈ sector n n, if T = S then ψ T * ψ S * 7 else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T hT
    rw [Finset.sum_ite_eq]; simp [hT]; ring
  rw [hrhs]
  apply Finset.sum_congr rfl; intro T _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro S _
  rw [← mul_add]
  by_cases hTS : T = S
  · subst hTS; simp only [ite_true]; congr 1
    have h1 : ∑ p ∈ T.val ∩ fermiSea, ∑ q ∈ T.val ∩ fermiSea,
        (if T.val.erase p = T.val.erase q then removeSign T.val p * removeSign T.val q else 0) =
        ((T.val ∩ fermiSea).card : ℝ) := by
      trans ∑ p ∈ T.val ∩ fermiSea, (1 : ℝ)
      · apply Finset.sum_congr rfl; intro p hp
        have hpT := (Finset.mem_inter.mp hp).1
        trans ∑ q ∈ T.val ∩ fermiSea, if q = p then removeSign T.val p * removeSign T.val q else 0
        · apply Finset.sum_congr rfl; intro q hq
          have hqT := (Finset.mem_inter.mp hq).1
          have heq : T.val.erase p = T.val.erase q ↔ q = p := by
            constructor
            · intro h; by_contra hne
              have hm : q ∈ T.val.erase p := Finset.mem_erase.mpr ⟨hne, hqT⟩
              rw [h] at hm; exact (Finset.notMem_erase q T.val) hm
            · intro h; subst h; rfl
          simp [heq]
        · rw [Finset.sum_ite_eq']; simp [hp, ← sq, removeSign_sq]
      · simp
    have h2 : ∑ p ∈ fermiSea \ T.val, ∑ q ∈ fermiSea \ T.val,
        (if insert p T.val = insert q T.val
          then removeSign (insert p T.val) p * removeSign (insert q T.val) q else 0) =
        ((fermiSea \ T.val).card : ℝ) := by
      trans ∑ p ∈ fermiSea \ T.val, (1 : ℝ)
      · apply Finset.sum_congr rfl; intro p hp
        trans ∑ q ∈ fermiSea \ T.val,
            if q = p then removeSign (insert p T.val) p * removeSign (insert q T.val) q else 0
        · apply Finset.sum_congr rfl; intro q hq
          have hq_not := (Finset.mem_sdiff.mp hq).2
          have heq : insert p T.val = insert q T.val ↔ q = p := by
            constructor
            · intro h; by_contra hne
              have hm : q ∈ insert p T.val := by rw [h]; exact Finset.mem_insert_self q T.val
              simp [hne, hq_not] at hm
            · intro h; subst h; rfl
          simp [heq]
        · rw [Finset.sum_ite_eq']; simp [hp, ← sq, removeSign_sq]
      · simp
    rw [h1, h2]
    have hcard : (fermiSea \ T.val).card + (T.val ∩ fermiSea).card = fermiSea.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter fermiSea T.val
    have h7 : fermiSea.card = 7 := fermiSea_card
    have hnat : (T.val ∩ fermiSea).card + (fermiSea \ T.val).card = 7 := by omega
    exact_mod_cast hnat
  · simp only [hTS, ite_false]
    have hval_ne : T.val ≠ S.val := fun h => hTS (Subtype.ext h)
    suffices hcancel :
        (∑ p ∈ T.val ∩ fermiSea, ∑ q ∈ S.val ∩ fermiSea,
          if T.val.erase p = S.val.erase q then removeSign T.val p * removeSign S.val q else 0) +
        (∑ p ∈ fermiSea \ S.val, ∑ q ∈ fermiSea \ T.val,
          if insert p S.val = insert q T.val
          then removeSign (insert p S.val) p * removeSign (insert q T.val) q else 0) = 0 by
      rw [hcancel, mul_zero]
    have hpair1 : ∀ p ∈ T.val ∩ fermiSea, ∀ q ∈ S.val ∩ fermiSea,
        (if T.val.erase p = S.val.erase q then removeSign T.val p * removeSign S.val q else 0) =
        (if p ∈ fermiSea \ S.val ∧ q ∈ fermiSea \ T.val ∧ insert p S.val = insert q T.val
          then removeSign T.val p * removeSign S.val q else 0) := by
      intro p hp q hq
      have hpT := (Finset.mem_inter.mp hp).1
      have hpf := (Finset.mem_inter.mp hp).2
      have hqS := (Finset.mem_inter.mp hq).1
      have hqf := (Finset.mem_inter.mp hq).2
      have hiff : T.val.erase p = S.val.erase q ↔
          p ∈ fermiSea \ S.val ∧ q ∈ fermiSea \ T.val ∧ insert p S.val = insert q T.val := by
        constructor
        · intro he
          have hp_notS : p ∉ S.val := by
            intro hpS
            by_cases hqp : p = q
            · subst hqp
              have := congrArg (insert p) he
              rw [Finset.insert_erase hpT, Finset.insert_erase hpS] at this
              exact hval_ne this
            · have hm : p ∈ S.val.erase q := Finset.mem_erase.mpr ⟨hqp, hpS⟩
              rw [← he] at hm; exact (Finset.notMem_erase p T.val) hm
          have hq_notT : q ∉ T.val := by
            intro hqT
            have hqp : q ≠ p := fun h => hp_notS (h ▸ hqS)
            have hm : q ∈ T.val.erase p := Finset.mem_erase.mpr ⟨hqp, hqT⟩
            rw [he] at hm; exact (Finset.notMem_erase q S.val) hm
          refine ⟨Finset.mem_sdiff.mpr ⟨hpf, hp_notS⟩, Finset.mem_sdiff.mpr ⟨hqf, hq_notT⟩, ?_⟩
          have : insert p (insert q (S.val.erase q)) = insert q (insert p (T.val.erase p)) := by
            rw [he, Finset.insert_comm]
          rwa [Finset.insert_erase hqS, Finset.insert_erase hpT] at this
        · rintro ⟨hpS, hqT, hins⟩
          have hp_notS : p ∉ S.val := (Finset.mem_sdiff.mp hpS).2
          have hq_notT : q ∉ T.val := (Finset.mem_sdiff.mp hqT).2
          ext x
          have hx := Finset.ext_iff.mp hins x
          simp only [Finset.mem_insert] at hx
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨hxp, hxT⟩
            rcases hx.mpr (Or.inr hxT) with rfl | hxS
            · exact absurd rfl hxp
            · exact ⟨fun hxq => hq_notT (hxq ▸ hxT), hxS⟩
          · rintro ⟨hxq, hxS⟩
            rcases hx.mp (Or.inr hxS) with rfl | hxT
            · exact absurd rfl hxq
            · exact ⟨fun hxp => hp_notS (hxp ▸ hxS), hxT⟩
      simp [hiff]
    rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (hpair1 p hp))]
    have hsum1 :
        ∑ p ∈ T.val ∩ fermiSea, ∑ q ∈ S.val ∩ fermiSea,
          (if p ∈ fermiSea \ S.val ∧ q ∈ fermiSea \ T.val ∧ insert p S.val = insert q T.val
            then removeSign T.val p * removeSign S.val q else 0) =
        ∑ p ∈ fermiSea \ S.val, ∑ q ∈ fermiSea \ T.val,
          if insert p S.val = insert q T.val
          then removeSign T.val p * removeSign S.val q else 0 := by
      -- Both sides equal the sum over (T \ S ∩ fermiSea) × (S \ T ∩ fermiSea)
      have hl : ∀ p ∈ T.val ∩ fermiSea,
          (∑ q ∈ S.val ∩ fermiSea,
            if p ∈ fermiSea \ S.val ∧ q ∈ fermiSea \ T.val ∧ insert p S.val = insert q T.val
            then removeSign T.val p * removeSign S.val q else 0) =
          if p ∈ fermiSea \ S.val then
            ∑ q ∈ (S.val ∩ fermiSea) ∩ (fermiSea \ T.val),
              if insert p S.val = insert q T.val then removeSign T.val p * removeSign S.val q else 0
          else 0 := by
        intro p _
        by_cases hp2 : p ∈ fermiSea \ S.val
        · rw [ite_eq_left hp2]
          trans ∑ q ∈ S.val ∩ fermiSea,
              if q ∈ fermiSea \ T.val ∧ insert p S.val = insert q T.val then removeSign T.val p * removeSign S.val q else 0
          · apply Finset.sum_congr rfl; intro q _; simp [hp2]
          · symm
            have := Finset.sum_subset (Finset.inter_subset_left (s₁ := S.val ∩ fermiSea) (s₂ := fermiSea \ T.val))
              (f := fun q => if q ∈ fermiSea \ T.val ∧ insert p S.val = insert q T.val then removeSign T.val p * removeSign S.val q else 0)
              (fun q hq1 hq => by
                have hnq : q ∉ fermiSea \ T.val := fun hm => hq (Finset.mem_inter.mpr ⟨hq1, hm⟩)
                simp [hnq])
            rw [← this]
            apply Finset.sum_congr rfl; intro q hq
            simp [(Finset.mem_inter.mp hq).2]
        · rw [ite_eq_right hp2]; apply Finset.sum_eq_zero; intro q _; simp [hp2]
      have hmid :
          ∑ p ∈ (T.val ∩ fermiSea) ∩ (fermiSea \ S.val),
            (∑ q ∈ (S.val ∩ fermiSea) ∩ (fermiSea \ T.val),
              if insert p S.val = insert q T.val then removeSign T.val p * removeSign S.val q else 0) =
          ∑ p ∈ T.val ∩ fermiSea, ∑ q ∈ S.val ∩ fermiSea,
            if p ∈ fermiSea \ S.val ∧ q ∈ fermiSea \ T.val ∧ insert p S.val = insert q T.val
            then removeSign T.val p * removeSign S.val q else 0 := by
        rw [Finset.sum_congr rfl hl, ← Finset.sum_filter]
        congr 1
      rw [← hmid]
      trans ∑ p ∈ (T.val ∩ fermiSea) ∩ (fermiSea \ S.val),
          ∑ q ∈ fermiSea \ T.val,
            if insert p S.val = insert q T.val then removeSign T.val p * removeSign S.val q else 0
      · apply Finset.sum_congr rfl; intro p hp
        have hpT : p ∈ T.val := (Finset.mem_inter.mp (Finset.mem_inter.mp hp).1).1
        apply Finset.sum_subset Finset.inter_subset_right
        intro q hq2 hq
        have hq_notS : q ∉ S.val := fun hm =>
          hq (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hm, (Finset.mem_sdiff.mp hq2).1⟩, hq2⟩)
        split_ifs with hins
        · exfalso
          have hmem : q ∈ insert p S.val := by rw [hins]; exact Finset.mem_insert_self q T.val
          have hq_notT : q ∉ T.val := (Finset.mem_sdiff.mp hq2).2
          rcases Finset.mem_insert.mp hmem with rfl | hqS
          · exact hq_notT hpT
          · exact hq_notS hqS
        · rfl
      · apply Finset.sum_subset Finset.inter_subset_right
        intro p hp2 hp
        apply Finset.sum_eq_zero; intro q hq2
        have hp_notT : p ∉ T.val := fun hm =>
          hp (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hm, (Finset.mem_sdiff.mp hp2).1⟩, hp2⟩)
        split_ifs with hins
        · exfalso
          have hmem : p ∈ insert q T.val := by rw [← hins]; exact Finset.mem_insert_self p S.val
          rcases Finset.mem_insert.mp hmem with rfl | hpT
          · have hp_notS : p ∉ S.val := (Finset.mem_sdiff.mp hp2).2
            have he := congrArg (fun X => X.erase p) hins
            rw [Finset.erase_insert hp_notS, Finset.erase_insert hp_notT] at he
            exact hval_ne he.symm
          · exact hp_notT hpT
        · rfl
    rw [hsum1, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro p hp
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro q hq
    split_ifs with hins
    · have hp_notS : p ∉ S.val := (Finset.mem_sdiff.mp hp).2
      have hq_notT : q ∉ T.val := (Finset.mem_sdiff.mp hq).2
      have hqS : q ∈ S.val := by
        have hm : q ∈ insert p S.val := by rw [hins]; exact Finset.mem_insert_self q T.val
        rcases Finset.mem_insert.mp hm with he | hqs
        · exfalso
          have hp_notT : p ∉ T.val := he ▸ hq_notT
          have := congrArg (fun X => X.erase p) hins
          rw [Finset.erase_insert hp_notS, he, Finset.erase_insert hp_notT] at this
          exact hval_ne this.symm
        · exact hqs
      have hT_eq : T.val = insert p (S.val.erase q) := by
        have hqp : p ≠ q := fun h => hp_notS (h ▸ hqS)
        have he := congrArg (fun X => X.erase q) hins
        rw [Finset.erase_insert hq_notT, Finset.erase_insert_of_ne hqp] at he
        exact he.symm
      have hneg := removeSign_insert_eq_neg hqS hp_notS hT_eq
      change removeSign (insert p S.val) q * removeSign (insert p S.val) p =
        -(removeSign S.val q * removeSign T.val p) at hneg
      rw [← hins, mul_comm (removeSign (insert p S.val) p), hneg]; ring
    · ring

/-! ### Section 2: `fiveInv` PSD helper and exact `n = 1` bounds -/

lemma fiveInv_psd {a0 b0 d1 eopp eorth : ℝ} (v : Fin 7 → ℝ)
    (ha0 : 0 < a0)
    (ht1u : 0 < d1 - eopp)
    (heg : 0 < d1 + eopp - 2 * eorth)
    (hdet : 0 < a0 * ((d1 + eopp + 4 * eorth) / 6) - b0 ^ 2) :
    0 ≤ a0 * v 3 ^ 2 +
        2 * b0 * v 3 * (v 0 + v 1 + v 2 + v 4 + v 5 + v 6) +
        d1 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2) +
        2 * eopp * (v 0 * v 6 + v 1 * v 5 + v 2 * v 4) +
        2 * eorth * ((v 0 + v 6) * (v 1 + v 5) + (v 0 + v 6) * (v 2 + v 4) + (v 1 + v 5) * (v 2 + v 4)) := by
  set s := v 0 + v 1 + v 2 + v 4 + v 5 + v 6
  set cunif := (d1 + eopp + 4 * eorth) / 6
  have hid :
      a0 * v 3 ^ 2 + 2 * b0 * v 3 * s +
        d1 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2) +
        2 * eopp * (v 0 * v 6 + v 1 * v 5 + v 2 * v 4) +
        2 * eorth * ((v 0 + v 6) * (v 1 + v 5) + (v 0 + v 6) * (v 2 + v 4) + (v 1 + v 5) * (v 2 + v 4)) =
      ((d1 - eopp) / 2) * ((v 0 - v 6) ^ 2 + (v 1 - v 5) ^ 2 + (v 2 - v 4) ^ 2) +
      ((d1 + eopp - 2 * eorth) / 12) *
        (3 * ((v 0 + v 6) - (v 1 + v 5)) ^ 2 + ((v 0 + v 6) + (v 1 + v 5) - 2 * (v 2 + v 4)) ^ 2) +
      a0 * (v 3 + (b0 / a0) * s) ^ 2 +
      ((a0 * cunif - b0 ^ 2) / a0) * s ^ 2 := by
    have hne : a0 ≠ 0 := ne_of_gt ha0
    simp only [s, cunif]; field_simp [hne]; ring
  rw [hid]
  have t1 : 0 ≤ ((d1 - eopp) / 2) * ((v 0 - v 6) ^ 2 + (v 1 - v 5) ^ 2 + (v 2 - v 4) ^ 2) := by
    positivity
  have t2 : 0 ≤ ((d1 + eopp - 2 * eorth) / 12) *
      (3 * ((v 0 + v 6) - (v 1 + v 5)) ^ 2 + ((v 0 + v 6) + (v 1 + v 5) - 2 * (v 2 + v 4)) ^ 2) := by
    positivity
  have t3 : 0 ≤ a0 * (v 3 + (b0 / a0) * s) ^ 2 := by positivity
  have t4 : 0 ≤ ((a0 * cunif - b0 ^ 2) / a0) * s ^ 2 := by positivity
  linarith

/-- Normalization helper: divide a nonzero real vector by `√(∑ w^2)`. -/
lemma rayleigh_of_unnorm {n : ℕ} (w : TrialVector n) (hi : ℝ)
    (hpos : 0 < ∑ S, w S ^ 2)
    (hray : (∑ T, ∑ S, w T * hamiltonian T.val S.val * w S) ≤ hi * ∑ S, w S ^ 2) :
    ∃ ψ : TrialVector n, IsNormalized ψ ∧ rayleighForm ψ ≤ hi := by
  set N := ∑ S, w S ^ 2
  refine ⟨fun S => w S / Real.sqrt N, ?_, ?_⟩
  · unfold IsNormalized
    have hsq : ∀ S, (w S / Real.sqrt N) ^ 2 = w S ^ 2 / N := fun S => by
      rw [div_pow, Real.sq_sqrt hpos.le]
    simp_rw [hsq, ← Finset.sum_div]
    exact div_self (ne_of_gt hpos)
  · unfold rayleighForm
    have hrew : ∑ T, ∑ S, (w T / Real.sqrt N) * hamiltonian T.val S.val * (w S / Real.sqrt N) =
        (∑ T, ∑ S, w T * hamiltonian T.val S.val * w S) / N := by
      have : ∀ T S, (w T / Real.sqrt N) * hamiltonian T.val S.val * (w S / Real.sqrt N) =
          (w T * hamiltonian T.val S.val * w S) / N := fun T S => by
        have hsqrt : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hpos.le
        calc (w T / Real.sqrt N) * hamiltonian T.val S.val * (w S / Real.sqrt N)
            = (w T * hamiltonian T.val S.val * w S) / (Real.sqrt N * Real.sqrt N) := by ring
          _ = _ := by rw [hsqrt]
      simp_rw [this, ← Finset.sum_div]
    rw [hrew, div_le_iff₀ hpos]
    exact hray

def s0Mode (p : Fin 7) : Mode := modeOfNat (s0Nats.getD p.val 0)
def outMode (q : Fin 20) : Mode := modeOfNat (outNats.getD q.val 0)

lemma s0Mode_mem (p : Fin 7) : s0Mode p ∈ fermiSea := by
  rw [mem_fermiSea_iff_modeIndex]; unfold s0Mode
  fin_cases p <;> norm_num [s0Nats, modeIndex, modeOfNat]

lemma s0Nats_lt (p : Fin 7) : s0Nats.getD p.val 0 < 27 := by
  fin_cases p <;> norm_num [s0Nats]

lemma outNats_lt (q : Fin 20) : outNats.getD q.val 0 < 27 := by
  fin_cases q <;> norm_num [outNats]

lemma outMode_not_mem (q : Fin 20) : outMode q ∉ fermiSea := by
  rw [mem_fermiSea_iff_not_outNats]; unfold outMode
  fin_cases q <;> norm_num [outNats, modeIndex, modeOfNat]

lemma s0Mode_inj : Function.Injective s0Mode := by
  intro a b h
  have he := modeOfNat_injOn (s0Nats_lt a) (s0Nats_lt b) h
  have hnd : s0Nats.Nodup := by decide
  have ha : a.val < s0Nats.length := by simp [s0Nats]
  have hb : b.val < s0Nats.length := by simp [s0Nats]
  have : s0Nats[a.val]'ha = s0Nats[b.val]'hb := by simpa [List.getD, ha, hb] using he
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp this)

lemma outMode_inj : Function.Injective outMode := by
  intro a b h
  have he := modeOfNat_injOn (outNats_lt a) (outNats_lt b) h
  have hnd : outNats.Nodup := by decide
  have ha : a.val < outNats.length := by simp [outNats]
  have hb : b.val < outNats.length := by simp [outNats]
  have : outNats[a.val]'ha = outNats[b.val]'hb := by simpa [List.getD, ha, hb] using he
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp this)

lemma exists_s0Mode {m : Mode} (hm : m ∈ fermiSea) : ∃ p : Fin 7, s0Mode p = m := by
  have hmem : modeIndex m ∈ s0Nats := (mem_fermiSea_iff_modeIndex m).mp hm
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨⟨k, by simpa [s0Nats] using hk⟩, ?_⟩
  unfold s0Mode; simp [List.getD, hk, hget, modeOfNat_modeIndex]

lemma exists_outMode {m : Mode} (hm : m ∉ fermiSea) : ∃ q : Fin 20, outMode q = m := by
  have hmem : modeIndex m ∈ outNats := (mem_fermiSea_iff_not_outNats m).mp hm
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨⟨k, by simpa [outNats] using hk⟩, ?_⟩
  unfold outMode; simp [List.getD, hk, hget, modeOfNat_modeIndex]

def mkS0T (n : ℕ) : Truncation n := ⟨fermiSea, rfl, by simp⟩

lemma mkS1_sdiff (p : Fin 7) (q : Fin 20) :
    (insert (outMode q) (fermiSea.erase (s0Mode p))) \ fermiSea = {outMode q} := by
  ext m
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨_, hm⟩, hnf⟩
    · rfl
    · exact absurd hm hnf
  · rintro rfl; exact ⟨Or.inl rfl, outMode_not_mem q⟩

lemma mkS1_sdiff' (p : Fin 7) (q : Fin 20) :
    fermiSea \ insert (outMode q) (fermiSea.erase (s0Mode p)) = {s0Mode p} := by
  ext m
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hmf, hns⟩; by_contra hne; exact hns (Or.inr ⟨hne, hmf⟩)
  · rintro rfl; refine ⟨s0Mode_mem p, ?_⟩
    rintro (he | ⟨hne, _⟩)
    · exact outMode_not_mem q (he ▸ s0Mode_mem p)
    · exact hne rfl

def mkS1T (n : ℕ) (hn : 1 ≤ n) (p : Fin 7) (q : Fin 20) : Truncation n :=
  ⟨insert (outMode q) (fermiSea.erase (s0Mode p)),
    by rw [Finset.card_insert_of_notMem (fun h => outMode_not_mem q (Finset.mem_of_mem_erase h)),
           Finset.card_erase_of_mem (s0Mode_mem p), fermiSea_card],
    by rw [mkS1_sdiff, Finset.card_singleton]; exact hn⟩

lemma mkS1T_inj {n : ℕ} (hn : 1 ≤ n) {p1 p2 : Fin 7} {q1 q2 : Fin 20}
    (h : mkS1T n hn p1 q1 = mkS1T n hn p2 q2) : p1 = p2 ∧ q1 = q2 := by
  have hv := congrArg Subtype.val h
  have hqe : outMode q1 = outMode q2 := Finset.singleton_injective (by
    have := congrArg (fun X => X \ fermiSea) hv
    simpa [mkS1T, mkS1_sdiff] using this)
  have hpe : s0Mode p1 = s0Mode p2 := Finset.singleton_injective (by
    have := congrArg (fun X => fermiSea \ X) hv
    simpa [mkS1T, mkS1_sdiff'] using this)
  exact ⟨s0Mode_inj hpe, outMode_inj hqe⟩

lemma mkS0T_ne_mkS1T {n : ℕ} (hn : 1 ≤ n) (p : Fin 7) (q : Fin 20) :
    mkS0T n ≠ mkS1T n hn p q := by
  intro h
  have := congrArg (fun X => X.val \ fermiSea) h
  simp only [mkS0T, mkS1T, Finset.sdiff_self, mkS1_sdiff] at this
  exact Finset.singleton_ne_empty _ this.symm

lemma sum_sector1_eq {n : ℕ} (hn : 1 ≤ n) (f : Truncation n → ℝ) :
    ∑ S ∈ sector n 1, f S = ∑ p : Fin 7, ∑ q : Fin 20, f (mkS1T n hn p q) := by
  rw [← Fintype.sum_prod_type']; symm
  apply Finset.sum_bij (fun pq _ => mkS1T n hn pq.1 pq.2)
  · intro pq _
    simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (mkS1T n hn pq.1 pq.2).val = insert (outMode pq.2) (fermiSea.erase (s0Mode pq.1)) from rfl,
      mkS1_sdiff, Finset.card_singleton]
  · intro a _ b _ h; exact Prod.ext (mkS1T_inj hn h).1 (mkS1T_inj hn h).2
  · intro S hS
    simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨qm, hqeq⟩ := Finset.card_eq_one.mp hS
    have hc2 : (fermiSea \ S.val).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_inter S.val fermiSea
      have h2 := Finset.card_sdiff_add_card_inter fermiSea S.val
      rw [Finset.inter_comm] at h2
      have hcard := S.property.1; omega
    obtain ⟨pm, hpeq⟩ := Finset.card_eq_one.mp hc2
    obtain ⟨pi, hpi⟩ := exists_s0Mode (Finset.mem_sdiff.mp (hpeq ▸ Finset.mem_singleton_self pm)).1
    obtain ⟨qi, hqi⟩ := exists_outMode (Finset.mem_sdiff.mp (hqeq ▸ Finset.mem_singleton_self qm)).2
    refine ⟨(pi, qi), Finset.mem_univ _, Subtype.ext ?_⟩
    ext m; simp only [mkS1T, hpi, hqi, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hnm, hmf⟩)
      · exact (Finset.mem_sdiff.mp (hqeq ▸ Finset.mem_singleton_self _)).1
      · by_contra hns
        have : m ∈ fermiSea \ S.val := Finset.mem_sdiff.mpr ⟨hmf, hns⟩
        rw [hpeq, Finset.mem_singleton] at this; exact hnm this
    · intro hms
      by_cases hmf : m ∈ fermiSea
      · right; refine ⟨fun h => ?_, hmf⟩
        subst h; exact (Finset.mem_sdiff.mp (hpeq ▸ Finset.mem_singleton_self _)).2 hms
      · left; have : m ∈ S.val \ fermiSea := Finset.mem_sdiff.mpr ⟨hms, hmf⟩
        rwa [hqeq, Finset.mem_singleton] at this
  · intro _ _; rfl

lemma sum_trunc1_eq (f : Truncation 1 → ℝ) :
    ∑ S : Truncation 1, f S = f (mkS0T 1) + ∑ p : Fin 7, ∑ q : Fin 20, f (mkS1T 1 le_rfl p q) := by
  classical
  have hsplit : (Finset.univ : Finset (Truncation 1)) = insert (mkS0T 1) (sector 1 1) := by
    ext S; simp only [Finset.mem_univ, Finset.mem_insert, sector, Finset.mem_filter, true_and, true_iff]
    have hle := S.property.2
    by_cases h0 : (S.val \ fermiSea).card = 0
    · left; apply Subtype.ext
      exact Finset.eq_of_subset_of_card_le
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)) (by change fermiSea.card ≤ S.val.card; rw [S.property.1])
    · right; omega
  have hnot : mkS0T 1 ∉ sector 1 1 := by
    intro h
    simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [show (mkS0T 1).val = fermiSea from rfl, Finset.sdiff_self, Finset.card_empty] at h
    omega
  rw [hsplit, Finset.sum_insert hnot, sum_sector1_eq le_rfl]

lemma sum_Rsector0_eq (f : Finset Mode → ℝ) :
    ∑ R ∈ Rsector 0, f R = ∑ p : Fin 7, f (fermiSea.erase (s0Mode p)) := by
  symm
  apply Finset.sum_bij (fun p _ => fermiSea.erase (s0Mode p))
  · intro p _; simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rw [Finset.card_erase_of_mem (s0Mode_mem p), fermiSea_card], ?_⟩
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _)]; simp
  · intro p1 _ p2 _ h
    apply s0Mode_inj; by_contra hne
    have hm : s0Mode p2 ∈ fermiSea.erase (s0Mode p1) := Finset.mem_erase.mpr ⟨Ne.symm hne, s0Mode_mem p2⟩
    rw [h] at hm; exact (Finset.notMem_erase _ _) hm
  · intro R hR
    simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    have hsub : R ⊆ fermiSea := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hR.2)
    have hc1 : (fermiSea \ R).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hsub; rw [hR.1, fermiSea_card] at this; omega
    obtain ⟨pm, hpm⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨pi, hpi⟩ := exists_s0Mode (Finset.mem_sdiff.mp (hpm ▸ Finset.mem_singleton_self pm)).1
    refine ⟨pi, Finset.mem_univ _, ?_⟩
    rw [hpi]; ext m; simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hne, hmf⟩; by_contra hnr
      have : m ∈ fermiSea \ R := Finset.mem_sdiff.mpr ⟨hmf, hnr⟩
      rw [hpm, Finset.mem_singleton] at this; exact hne this
    · intro hmr; refine ⟨fun h => ?_, hsub hmr⟩
      subst h; exact (Finset.mem_sdiff.mp (hpm ▸ Finset.mem_singleton_self _)).2 hmr
  · intro _ _; rfl

lemma sum_Tsector1_eq (f : Finset Mode → ℝ) :
    ∑ T ∈ Tsector 1, f T = ∑ q : Fin 20, f (insert (outMode q) fermiSea) := by
  symm
  have hsd : ∀ q : Fin 20, insert (outMode q) fermiSea \ fermiSea = {outMode q} := fun q => by
    ext m; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hm, hnf⟩
      · rfl
      · exact absurd hm hnf
    · rintro rfl; exact ⟨Or.inl rfl, outMode_not_mem q⟩
  apply Finset.sum_bij (fun q _ => insert (outMode q) fermiSea)
  · intro q _; simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rw [Finset.card_insert_of_notMem (outMode_not_mem q), fermiSea_card], by rw [hsd]; simp⟩
  · intro q1 _ q2 _ h
    apply outMode_inj; apply Finset.singleton_injective
    have := congrArg (fun X => X \ fermiSea) h; rwa [hsd, hsd] at this
  · intro T hT
    simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨qm, hqm⟩ := Finset.card_eq_one.mp hT.2
    obtain ⟨qi, hqi⟩ := exists_outMode (Finset.mem_sdiff.mp (hqm ▸ Finset.mem_singleton_self qm)).2
    have hsub : fermiSea ⊆ T := by
      have h1 := Finset.card_sdiff_add_card_inter T fermiSea
      rw [hT.1, hT.2] at h1
      have : (T ∩ fermiSea).card = fermiSea.card := by rw [fermiSea_card]; omega
      exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_right this.ge) ▸ Finset.inter_subset_left
    refine ⟨qi, Finset.mem_univ _, ?_⟩
    rw [hqi]; ext m; simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hm)
      · exact (Finset.mem_sdiff.mp (hqm ▸ Finset.mem_singleton_self _)).1
      · exact hsub hm
    · intro hm
      by_cases hmf : m ∈ fermiSea
      · exact Or.inr hmf
      · left; have : m ∈ T \ fermiSea := Finset.mem_sdiff.mpr ⟨hm, hmf⟩
        rwa [hqm, Finset.mem_singleton] at this
  · intro _ _; rfl

lemma fermiSea_kinetic : kineticEnergy fermiSea = 0 := by
  unfold kineticEnergy
  have hmom : ∀ ax : Fin 3, ∑ p ∈ fermiSea, momentum p ax = 0 := by
    intro ax; rw [fermiSea_eq_ofList, sum_modeOfList _ (by decide) (by decide)]
    fin_cases ax <;> norm_num [s0Nats, momentum, modeOfNat]
  simp [hmom]

lemma s1_kinetic_eq (p : Fin 7) (q : Fin 20) :
    kineticEnergy (insert (outMode q) (fermiSea.erase (s0Mode p))) =
    normSq (outMode q) - normSq (s0Mode p) +
      ∑ ax : Fin 3, (momentum (outMode q) ax - momentum (s0Mode p) ax) ^ 2 := by
  have hq_er : outMode q ∉ fermiSea.erase (s0Mode p) :=
    fun h => outMode_not_mem q (Finset.mem_of_mem_erase h)
  have hmom0 : ∀ ax : Fin 3, ∑ m ∈ fermiSea, momentum m ax = 0 := by
    intro ax; rw [fermiSea_eq_ofList, sum_modeOfList _ (by decide) (by decide)]
    fin_cases ax <;> norm_num [s0Nats, momentum, modeOfNat]
  unfold kineticEnergy
  rw [Finset.sum_insert hq_er, Finset.sum_erase_eq_sub (s0Mode_mem p)]
  have hax : ∀ ax : Fin 3,
      ∑ m ∈ insert (outMode q) (fermiSea.erase (s0Mode p)), momentum m ax =
      momentum (outMode q) ax - momentum (s0Mode p) ax := by
    intro ax; rw [Finset.sum_insert hq_er, Finset.sum_erase_eq_sub (s0Mode_mem p), hmom0 ax]; ring
  simp_rw [hax]; ring

def s1K (p : Fin 7) (q : Fin 20) : ℤ :=
  2 * normSq (outMode q) -
  2 * (momentum (s0Mode p) 0 * momentum (outMode q) 0 +
       momentum (s0Mode p) 1 * momentum (outMode q) 1 +
       momentum (s0Mode p) 2 * momentum (outMode q) 2)

lemma s1_kinetic_eq_s1K (p : Fin 7) (q : Fin 20) :
    kineticEnergy (mkS1T 1 le_rfl p q).val = s1K p q := by
  change kineticEnergy (insert (outMode q) (fermiSea.erase (s0Mode p))) = _
  rw [s1_kinetic_eq, Fin.sum_univ_three]; simp only [s1K, normSq_expand]; ring

lemma rayleigh_eq_chevy_1 (ψ : TrialVector 1) :
    let x : Fin 7 → Fin 20 → ℝ := fun p q =>
      removeSign fermiSea (s0Mode p) * removeSign (mkS1T 1 le_rfl p q).val (outMode q) * ψ (mkS1T 1 le_rfl p q)
    (∑ S : Truncation 1, ψ S ^ 2 = ψ (mkS0T 1) ^ 2 + ∑ p : Fin 7, ∑ q : Fin 20, x p q ^ 2) ∧
    (rayleighForm ψ =
      (∑ p : Fin 7, ∑ q : Fin 20, ((s1K p q : ℝ) - 7 * c0) * x p q ^ 2) +
      c0 * (∑ q : Fin 20, (∑ p : Fin 7, x p q) ^ 2) -
      c0 * (∑ p : Fin 7, (ψ (mkS0T 1) + ∑ q : Fin 20, x p q) ^ 2)) := by
  classical
  intro x
  have hx_sq : ∀ p q, x p q ^ 2 = ψ (mkS1T 1 le_rfl p q) ^ 2 := fun p q => by
    simp only [x, mul_pow, removeSign_sq, one_mul]
  constructor
  · rw [sum_trunc1_eq]; simp_rw [hx_sq]
  · rw [rayleighForm_eq_kinetic_sub_annihilate]
    have hRsplit : ∑ R : Finset Mode, annihilate ψ R ^ 2 =
        (∑ R ∈ Rsector 0, annihilate ψ R ^ 2) + (∑ R ∈ Rsector 1, annihilate ψ R ^ 2) := by
      have hsub : ∀ R : Finset Mode, R ∉ Rsector 0 ∪ Rsector 1 → annihilate ψ R = 0 := by
        intro R hR; unfold annihilate
        apply Finset.sum_eq_zero; intro S _
        apply Finset.sum_eq_zero; intro m hm
        split_ifs with he
        · exfalso; apply hR
          have hRc : R.card = 6 := by rw [← he, Finset.card_erase_of_mem hm, S.property.1, fermiSea_card]
          have hRle : (R \ fermiSea).card ≤ 1 :=
            (Finset.card_le_card (by rw [← he]; exact Finset.sdiff_subset_sdiff (Finset.erase_subset m S.val) (Finset.Subset.refl _))).trans S.property.2
          simp only [Finset.mem_union, Rsector, Finset.mem_filter, Finset.mem_univ, true_and, hRc]; omega
        · rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Rsector 0 ∪ Rsector 1))]
      · rw [Finset.sum_union]; rw [Finset.disjoint_left]
        intro R h0 h1
        simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
      · intro R _ hR; simp [hsub R hR]
    have hcar := car_hole_sector 1 ψ
    rw [hRsplit]
    have hkin_sum : ∑ S : Truncation 1, (kineticEnergy S.val : ℝ) * ψ S ^ 2 =
        ∑ p : Fin 7, ∑ q : Fin 20, (s1K p q : ℝ) * x p q ^ 2 := by
      rw [sum_trunc1_eq]; change (kineticEnergy fermiSea : ℝ) * ψ (mkS0T 1) ^ 2 + _ = _
      rw [fermiSea_kinetic]; simp only [Int.cast_zero, zero_mul, zero_add]
      apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
      rw [s1_kinetic_eq_s1K, hx_sq]
    have hsec1_sum : ∑ S ∈ sector 1 1, ψ S ^ 2 = ∑ p : Fin 7, ∑ q : Fin 20, x p q ^ 2 := by
      rw [sum_sector1_eq le_rfl]; simp_rw [hx_sq]
    have hR0_sum : ∑ R ∈ Rsector 0, annihilate ψ R ^ 2 =
        ∑ p : Fin 7, (ψ (mkS0T 1) + ∑ q : Fin 20, x p q) ^ 2 := by
      rw [sum_Rsector0_eq]
      apply Finset.sum_congr rfl; intro p _
      have hann : annihilate ψ (fermiSea.erase (s0Mode p)) =
          removeSign fermiSea (s0Mode p) * (ψ (mkS0T 1) + ∑ q : Fin 20, x p q) := by
        unfold annihilate; rw [sum_trunc1_eq]
        have h0_val : (∑ m ∈ (mkS0T 1).val, if (mkS0T 1).val.erase m = fermiSea.erase (s0Mode p)
            then removeSign (mkS0T 1).val m * ψ (mkS0T 1) else 0) =
            removeSign fermiSea (s0Mode p) * ψ (mkS0T 1) := by
          change (∑ m ∈ fermiSea, if fermiSea.erase m = fermiSea.erase (s0Mode p)
            then removeSign fermiSea m * ψ (mkS0T 1) else 0) = _
          trans ∑ m ∈ fermiSea, if m = s0Mode p then removeSign fermiSea m * ψ (mkS0T 1) else 0
          · apply Finset.sum_congr rfl; intro m hm
            have heq : fermiSea.erase m = fermiSea.erase (s0Mode p) ↔ m = s0Mode p := by
              constructor
              · intro h; by_contra hne
                have hmem : m ∈ fermiSea.erase (s0Mode p) := Finset.mem_erase.mpr ⟨hne, hm⟩
                rw [← h] at hmem; exact (Finset.notMem_erase _ _) hmem
              · rintro rfl; rfl
            simp [heq]
          · rw [Finset.sum_ite_eq']; simp [s0Mode_mem p]
        have h1_val : ∀ p' : Fin 7, ∀ q : Fin 20,
            (∑ m ∈ (mkS1T 1 le_rfl p' q).val, if (mkS1T 1 le_rfl p' q).val.erase m = fermiSea.erase (s0Mode p)
              then removeSign (mkS1T 1 le_rfl p' q).val m * ψ (mkS1T 1 le_rfl p' q) else 0) =
            if p' = p then removeSign fermiSea (s0Mode p) * x p q else 0 := by
          intro p' q
          by_cases hpp : p' = p
          · subst hpp; rw [ite_eq_left rfl]
            have hq_mem : outMode q ∈ (mkS1T 1 le_rfl p' q).val := Finset.mem_insert_self _ _
            have hq_er : (mkS1T 1 le_rfl p' q).val.erase (outMode q) = fermiSea.erase (s0Mode p') :=
              Finset.erase_insert (fun h => outMode_not_mem q (Finset.mem_of_mem_erase h))
            trans ∑ m ∈ (mkS1T 1 le_rfl p' q).val, if m = outMode q
                then removeSign (mkS1T 1 le_rfl p' q).val m * ψ (mkS1T 1 le_rfl p' q) else 0
            · apply Finset.sum_congr rfl; intro m hm
              have heq : (mkS1T 1 le_rfl p' q).val.erase m = fermiSea.erase (s0Mode p') ↔ m = outMode q := by
                rw [← hq_er]; constructor
                · intro h; by_contra hne
                  have hmem : m ∈ (mkS1T 1 le_rfl p' q).val.erase (outMode q) := Finset.mem_erase.mpr ⟨hne, hm⟩
                  rw [← h] at hmem; exact (Finset.notMem_erase _ _) hmem
                · rintro rfl; rfl
              simp [heq]
            · rw [Finset.sum_ite_eq']; simp only [hq_mem, ite_true, x]
              have hsq := removeSign_sq fermiSea (s0Mode p')
              calc removeSign (mkS1T 1 le_rfl p' q).val (outMode q) * ψ (mkS1T 1 le_rfl p' q)
                  = removeSign fermiSea (s0Mode p') ^ 2 * removeSign (mkS1T 1 le_rfl p' q).val (outMode q) * ψ (mkS1T 1 le_rfl p' q) := by rw [hsq, one_mul]
                _ = _ := by ring
          · rw [ite_eq_right hpp]
            apply Finset.sum_eq_zero; intro m _
            split_ifs with he
            · exfalso
              have hp'_not : s0Mode p' ∉ (mkS1T 1 le_rfl p' q).val.erase m := by
                intro h; have h1 := Finset.mem_of_mem_erase h
                simp only [mkS1T, Finset.mem_insert, Finset.mem_erase] at h1
                rcases h1 with h1 | ⟨hne, _⟩
                · exact outMode_not_mem q (h1 ▸ s0Mode_mem p')
                · exact hne rfl
              have hp'_in : s0Mode p' ∈ fermiSea.erase (s0Mode p) :=
                Finset.mem_erase.mpr ⟨fun h => hpp (s0Mode_inj h), s0Mode_mem p'⟩
              rw [← he] at hp'_in; exact hp'_not hp'_in
            · rfl
        rw [h0_val]; simp_rw [h1_val]
        simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
        rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ite_true, ← Finset.mul_sum, mul_add]
      rw [hann, mul_pow, removeSign_sq, one_mul]
    have hT1_sum : ∑ T ∈ Tsector 1, createHole 1 ψ T ^ 2 =
        ∑ q : Fin 20, (∑ p : Fin 7, x p q) ^ 2 := by
      rw [sum_Tsector1_eq]
      apply Finset.sum_congr rfl; intro q _
      set Tq := insert (outMode q) fermiSea
      have hcr : createHole 1 ψ Tq = -removeSign Tq (outMode q) * ∑ p : Fin 7, x p q := by
        unfold createHole; rw [sum_sector1_eq le_rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        trans ∑ q' : Fin 20, if q' = q then -removeSign Tq (outMode q) * x p q else 0
        · apply Finset.sum_congr rfl; intro q' _
          by_cases hqq : q' = q
          · subst hqq; rw [ite_eq_left rfl]
            trans ∑ m ∈ fermiSea, if m = s0Mode p then removeSign Tq m * ψ (mkS1T 1 le_rfl p q') else 0
            · apply Finset.sum_congr rfl; intro m hm
              have hiff : (insert m (mkS1T 1 le_rfl p q').val = Tq ∧ m ∉ (mkS1T 1 le_rfl p q').val) ↔ m = s0Mode p := by
                constructor
                · rintro ⟨_, hnm⟩; by_contra hne
                  exact hnm (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hm⟩))
                · rintro rfl; constructor
                  · ext y; simp only [mkS1T, Tq, Finset.mem_insert, Finset.mem_erase]
                    constructor
                    · rintro (rfl | rfl | ⟨_, hy⟩)
                      · exact Or.inr (s0Mode_mem p)
                      · exact Or.inl rfl
                      · exact Or.inr hy
                    · rintro (rfl | hy)
                      · exact Or.inr (Or.inl rfl)
                      · by_cases hyp : y = s0Mode p
                        · exact Or.inl hyp
                        · exact Or.inr (Or.inr ⟨hyp, hy⟩)
                  · intro h; simp only [mkS1T, Finset.mem_insert, Finset.mem_erase] at h
                    rcases h with h | ⟨hne, _⟩
                    · exact outMode_not_mem q' (h ▸ s0Mode_mem p)
                    · exact hne rfl
              simp [hiff]
            · rw [Finset.sum_ite_eq']; simp only [s0Mode_mem p, ite_true, x]
              have hneg := removeSign_insert_eq_neg (s0Mode_mem p) (outMode_not_mem q')
                (rfl : (mkS1T 1 le_rfl p q').val = insert (outMode q') (fermiSea.erase (s0Mode p)))
              change removeSign Tq (s0Mode p) * removeSign Tq (outMode q') =
                -(removeSign fermiSea (s0Mode p) * removeSign (mkS1T 1 le_rfl p q').val (outMode q')) at hneg
              have hqsq := removeSign_sq Tq (outMode q')
              calc removeSign Tq (s0Mode p) * ψ (mkS1T 1 le_rfl p q')
                  = removeSign Tq (outMode q') * (removeSign Tq (s0Mode p) * removeSign Tq (outMode q')) *
                      ψ (mkS1T 1 le_rfl p q') := by
                    calc _ = removeSign Tq (s0Mode p) * (removeSign Tq (outMode q') ^ 2) * ψ (mkS1T 1 le_rfl p q') := by rw [hqsq, mul_one]
                      _ = _ := by ring
                _ = _ := by rw [hneg]; ring
          · rw [ite_eq_right hqq]; apply Finset.sum_eq_zero; intro m _
            split_ifs with hcond
            · exfalso
              have hmem : outMode q' ∈ Tq := by rw [← hcond.1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              rcases Finset.mem_insert.mp hmem with he | hf
              · exact hqq (outMode_inj he)
              · exact outMode_not_mem q' hf
            · rfl
        · rw [Finset.sum_ite_eq']; simp
      rw [hcr, mul_pow, neg_sq, removeSign_sq, one_mul]
    rw [hkin_sum, hR0_sum]
    have hR1_eq : ∑ R ∈ Rsector 1, annihilate ψ R ^ 2 =
        7 * (∑ p : Fin 7, ∑ q : Fin 20, x p q ^ 2) - ∑ q : Fin 20, (∑ p : Fin 7, x p q) ^ 2 := by
      rw [hsec1_sum, hT1_sum] at hcar; linarith
    rw [hR1_eq]
    have hsub : (∑ p : Fin 7, ∑ q : Fin 20, (s1K p q : ℝ) * x p q ^ 2) -
        c0 * (7 * ∑ p : Fin 7, ∑ q : Fin 20, x p q ^ 2) =
        ∑ p : Fin 7, ∑ q : Fin 20, ((s1K p q : ℝ) - 7 * c0) * x p q ^ 2 := by
      rw [← mul_assoc, mul_comm c0 7, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro p _
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro q _; ring
    linarith

/-! ### Section 3: Complete proof of `RayleighBounds 1 (-1775 / 1000) (-1773 / 1000)` -/

def n1WitnessVal (p : Fin 7) (q : Fin 20) : ℤ :=
  let pm := s0Mode p; let qm := outMode q
  let dp := normSq pm; let dq := normSq qm
  let dot := momentum pm 0 * momentum qm 0 + momentum pm 1 * momentum qm 1 + momentum pm 2 * momentum qm 2
  if dp = 0 then (if dq = 2 then 13 else 10)
  else if dq = 2 then (if dot = -1 then 11 else if dot = 0 then 15 else 26)
  else (if dot = -1 then 9 else 16)

lemma s1K_mem (p : Fin 7) (q : Fin 20) :
    s1K p q = 2 ∨ s1K p q = 4 ∨ s1K p q = 6 ∨ s1K p q = 8 := by
  revert p q; decide

lemma s1K_ge_two (p : Fin 7) (q : Fin 20) : (2 : ℤ) ≤ s1K p q := by
  rcases s1K_mem p q with h | h | h | h <;> omega

lemma s1_shell_counts (q : Fin 20) :
    (if normSq (outMode q) = 2 then (2, 3, 2, 0) else (0, 3, 1, 3)) =
    ((List.finRange 7).countP (fun p => s1K p q == 2),
     (List.finRange 7).countP (fun p => s1K p q == 4),
     (List.finRange 7).countP (fun p => s1K p q == 6),
     (List.finRange 7).countP (fun p => s1K p q == 8)) := by
  revert q; decide

def d1Num (k : ℤ) : ℤ :=
  if k = 2 then 2121*3001*3881
  else if k = 4 then 1241*3001*3881
  else if k = 6 then 1241*2121*3881
  else 1241*2121*3001

def sh2List : List (Fin 20) := (List.finRange 20).filter (fun q => normSq (outMode q) == 2)
def sh3List : List (Fin 20) := (List.finRange 20).filter (fun q => normSq (outMode q) != 2)

lemma s1_sum_d_eq (i : Fin 7) :
    ((List.finRange 20).map (fun q => d1Num (s1K i q))).sum =
    if i = 3 then 12 * d1Num 4 + 8 * d1Num 6
    else 4 * d1Num 2 + 8 * d1Num 4 + 4 * d1Num 6 + 4 * d1Num 8 := by
  revert i; decide

lemma s1_sum_dd2_eq (i j : Fin 7) :
    (sh2List.map (fun q => d1Num (s1K i q) * d1Num (s1K j q))).sum =
    if i = 3 ∧ j = 3 then 12 * d1Num 4 ^ 2
    else if (i = 3 ∧ j ≠ 3) ∨ (i ≠ 3 ∧ j = 3) then 4 * d1Num 4 * (d1Num 2 + d1Num 4 + d1Num 6)
    else if i = j then 4 * (d1Num 2 ^ 2 + d1Num 4 ^ 2 + d1Num 6 ^ 2)
    else if i.val + j.val = 6 then 8 * d1Num 2 * d1Num 6 + 4 * d1Num 4 ^ 2
    else (d1Num 2 + 2 * d1Num 4 + d1Num 6) ^ 2 - 4 * d1Num 4 ^ 2 := by
  revert i j; decide

lemma s1_sum_dd3_eq (i j : Fin 7) :
    (sh3List.map (fun q => d1Num (s1K i q) * d1Num (s1K j q))).sum =
    if i = 3 ∧ j = 3 then 8 * d1Num 6 ^ 2
    else if (i = 3 ∧ j ≠ 3) ∨ (i ≠ 3 ∧ j = 3) then 4 * d1Num 6 * (d1Num 4 + d1Num 8)
    else if i = j then 4 * (d1Num 4 ^ 2 + d1Num 8 ^ 2)
    else if i.val + j.val = 6 then 8 * d1Num 4 * d1Num 8
    else 2 * (d1Num 4 + d1Num 8) ^ 2 := by
  revert i j; decide

lemma n1_witness_ineq :
    let N1Z : ℤ := 351 ^ 2 + ∑ p : Fin 7, ∑ q : Fin 20, n1WitnessVal p q ^ 2
    let KE1Z : ℤ := ∑ p : Fin 7, ∑ q : Fin 20, s1K p q * n1WitnessVal p q ^ 2
    let Q1Z : ℤ := ∑ q : Fin 20, (∑ p : Fin 7, n1WitnessVal p q) ^ 2
    let P1Z : ℤ := ∑ p : Fin 7, (351 + ∑ q : Fin 20, n1WitnessVal p q) ^ 2
    1000 * (22 * KE1Z - 21 * (N1Z - 351 ^ 2) + 3 * (Q1Z - P1Z)) ≤ -1773 * (22 * N1Z) := by
  decide

theorem rayleigh_bounds_1 : RayleighBounds 1 (-1775 / 1000) (-1773 / 1000) := by
  constructor
  · intro ψ hnorm
    have hch := rayleigh_eq_chevy_1 ψ
    dsimp only at hch
    set x : Fin 7 → Fin 20 → ℝ := fun p q =>
      removeSign fermiSea (s0Mode p) * removeSign (mkS1T 1 le_rfl p q).val (outMode q) * ψ (mkS1T 1 le_rfl p q)
    set φ : Fin 7 → ℝ := fun p => ψ (mkS0T 1) + ∑ q : Fin 20, x p q
    set lam : ℝ := -1775 / 1000
    set D : Fin 7 → Fin 20 → ℝ := fun p q => (s1K p q : ℝ) - 7 * c0 - lam
    have hD_pos : ∀ p q, 0 < D p q := fun p q => by
      have hge : (2 : ℝ) ≤ (s1K p q : ℝ) := by exact_mod_cast s1K_ge_two p q
      simp only [D, c0, lam]; linarith
    suffices hge : 0 ≤ rayleighForm ψ - lam * ∑ S, ψ S ^ 2 by
      rw [hnorm, mul_one] at hge; linarith
    rw [hch.1, hch.2]
    have hlhs :
        (∑ p : Fin 7, ∑ q : Fin 20, ((s1K p q : ℝ) - 7 * c0) * x p q ^ 2) +
        c0 * (∑ q : Fin 20, (∑ p : Fin 7, x p q) ^ 2) -
        c0 * (∑ p : Fin 7, φ p ^ 2) -
        lam * (ψ (mkS0T 1) ^ 2 + ∑ p : Fin 7, ∑ q : Fin 20, x p q ^ 2) =
        (-lam) * ψ (mkS0T 1) ^ 2 - 2 * c0 * ψ (mkS0T 1) * (∑ p : Fin 7, φ p) +
        (∑ q : Fin 20, ((∑ p : Fin 7, D p q * x p q ^ 2) + c0 * (∑ p : Fin 7, x p q) ^ 2 -
          2 * c0 * ∑ p : Fin 7, φ p * x p q)) +
        c0 * ∑ p : Fin 7, φ p ^ 2 := by
      have hφ_sum : ∑ p : Fin 7, φ p ^ 2 =
          ψ (mkS0T 1) * (∑ p : Fin 7, φ p) + ∑ q : Fin 20, ∑ p : Fin 7, φ p * x p q := by
        calc ∑ p : Fin 7, φ p ^ 2
            = ∑ p : Fin 7, (φ p * ψ (mkS0T 1) + φ p * ∑ q : Fin 20, x p q) := by
              apply Finset.sum_congr rfl; intro p _; simp only [φ]; ring
          _ = (∑ p : Fin 7, φ p * ψ (mkS0T 1)) + ∑ p : Fin 7, ∑ q : Fin 20, φ p * x p q := by
              rw [Finset.sum_add_distrib]; simp_rw [Finset.mul_sum]
          _ = _ := by rw [← Finset.sum_mul, mul_comm, Finset.sum_comm]
      have hD_sum : ∑ q : Fin 20, ∑ p : Fin 7, D p q * x p q ^ 2 =
          (∑ p : Fin 7, ∑ q : Fin 20, ((s1K p q : ℝ) - 7 * c0) * x p q ^ 2) -
          lam * ∑ p : Fin 7, ∑ q : Fin 20, x p q ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro q _; simp only [D]; ring
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hD_sum, hφ_sum]; ring
    rw [hlhs]
    have hpsi0_sq : (-lam) * ψ (mkS0T 1) ^ 2 - 2 * c0 * ψ (mkS0T 1) * (∑ p : Fin 7, φ p) ≥
        -(c0 ^ 2 / (-lam)) * (∑ p : Fin 7, φ p) ^ 2 := by
      have hlam_pos : 0 < -lam := by norm_num [lam]
      have : (-lam) * ψ (mkS0T 1) ^ 2 - 2 * c0 * ψ (mkS0T 1) * (∑ p : Fin 7, φ p) +
          (c0 ^ 2 / (-lam)) * (∑ p : Fin 7, φ p) ^ 2 =
          (-lam) * (ψ (mkS0T 1) - (c0 / (-lam)) * (∑ p : Fin 7, φ p)) ^ 2 := by
        field_simp [ne_of_gt hlam_pos]; ring
      linarith [mul_nonneg hlam_pos.le (sq_nonneg (ψ (mkS0T 1) - (c0 / (-lam)) * (∑ p : Fin 7, φ p)))]
    have hq_sm : ∀ q : Fin 20,
        let invd : Fin 7 → ℝ := fun p => (D p q)⁻¹
        let sig : ℝ := ∑ p : Fin 7, invd p
        (∑ p : Fin 7, D p q * x p q ^ 2) + c0 * (∑ p : Fin 7, x p q) ^ 2 -
          2 * c0 * ∑ p : Fin 7, φ p * x p q ≥
        -(c0 ^ 2 * ((∑ p : Fin 7, invd p * φ p ^ 2) -
          (c0 / (1 + c0 * sig)) * (∑ p : Fin 7, invd p * φ p) ^ 2)) := by
      intro q invd sig
      have hsig_pos : 0 < sig := Finset.sum_pos (fun p _ => inv_pos.mpr (hD_pos p q)) ⟨0, Finset.mem_univ _⟩
      have hden_pos : 0 < 1 + c0 * sig := by
        have hc : 0 < c0 := by norm_num [c0]
        positivity
      set α : ℝ := c0 ^ 2 * (∑ p : Fin 7, invd p * φ p) / (1 + c0 * sig)
      set xh : Fin 7 → ℝ := fun p => c0 * invd p * φ p - α * invd p
      have hsum_xh : ∑ p : Fin 7, xh p = α / c0 := by
        have : ∑ p : Fin 7, xh p = c0 * (∑ p : Fin 7, invd p * φ p) - α * sig := by
          simp only [xh, sig, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
        rw [this]; simp only [α]; have hc : c0 ≠ 0 := by norm_num [c0]
        field_simp [ne_of_gt hden_pos, hc]; ring
      have hopt : ∀ p : Fin 7, D p q * xh p + c0 * (∑ p' : Fin 7, xh p') = c0 * φ p := by
        intro p; rw [hsum_xh]
        have hDne : D p q ≠ 0 := ne_of_gt (hD_pos p q)
        have hc : c0 ≠ 0 := by norm_num [c0]
        simp only [xh, invd]; field_simp [hDne, hc]; ring
      have hlin : ∑ p : Fin 7, (D p q * xh p + c0 * (∑ p' : Fin 7, xh p')) * x p q =
          c0 * ∑ p : Fin 7, φ p * x p q := by
        simp_rw [hopt, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      have hlin_h : ∑ p : Fin 7, (D p q * xh p + c0 * (∑ p' : Fin 7, xh p')) * xh p =
          c0 * ∑ p : Fin 7, φ p * xh p := by
        simp_rw [hopt, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      have hquad_h : c0 * ∑ p : Fin 7, φ p * xh p =
          c0 ^ 2 * ((∑ p : Fin 7, invd p * φ p ^ 2) -
            (c0 / (1 + c0 * sig)) * (∑ p : Fin 7, invd p * φ p) ^ 2) := by
        have : ∑ p : Fin 7, φ p * xh p =
            c0 * (∑ p : Fin 7, invd p * φ p ^ 2) - α * (∑ p : Fin 7, invd p * φ p) := by
          calc ∑ p : Fin 7, φ p * xh p
              = ∑ p : Fin 7, (c0 * (invd p * φ p ^ 2) - α * (invd p * φ p)) := by
                apply Finset.sum_congr rfl; intro p _; simp only [xh]; ring
            _ = c0 * (∑ p : Fin 7, invd p * φ p ^ 2) - α * (∑ p : Fin 7, invd p * φ p) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [this]; simp only [α]; field_simp [ne_of_gt hden_pos]
      have hsq_exp :
          (∑ p : Fin 7, D p q * (x p q - xh p) ^ 2) + c0 * (∑ p : Fin 7, (x p q - xh p)) ^ 2 =
          (∑ p : Fin 7, D p q * x p q ^ 2) + c0 * (∑ p : Fin 7, x p q) ^ 2 -
          2 * ∑ p : Fin 7, (D p q * xh p + c0 * (∑ p' : Fin 7, xh p')) * x p q +
          ∑ p : Fin 7, (D p q * xh p + c0 * (∑ p' : Fin 7, xh p')) * xh p := by
        have hs1 : ∑ p : Fin 7, D p q * (x p q - xh p) ^ 2 =
            (∑ p : Fin 7, D p q * x p q ^ 2) - 2 * (∑ p : Fin 7, D p q * xh p * x p q) +
            (∑ p : Fin 7, D p q * xh p * xh p) := by
          calc ∑ p : Fin 7, D p q * (x p q - xh p) ^ 2
              = ∑ p : Fin 7, (D p q * x p q ^ 2 - 2 * (D p q * xh p * x p q) + D p q * xh p * xh p) := by
                apply Finset.sum_congr rfl; intro p _; ring
            _ = _ := by simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hs1, Finset.sum_sub_distrib]
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hnn : 0 ≤ (∑ p : Fin 7, D p q * (x p q - xh p) ^ 2) + c0 * (∑ p : Fin 7, (x p q - xh p)) ^ 2 := by
        apply add_nonneg
        · exact Finset.sum_nonneg (fun p _ => mul_nonneg (hD_pos p q).le (sq_nonneg _))
        · have hc : 0 < c0 := by norm_num [c0]
          positivity
      rw [hlin, hlin_h, hquad_h] at hsq_exp
      linarith
    have hq_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 20))) (fun q _ => hq_sm q)
    set a0 : ℝ := 181327528415732548736769 / 3061047894919361966808266
    set b0 : ℝ := -13531465547493877748670 / 1530523947459680983404133
    set d1 : ℝ := 2273661212338400027416145251977849 / 44243710764176054958367203482667386
    set eopp : ℝ := -13531465547493877748670 / 1530523947459680983404133
    set eorth : ℝ := -191089201329641145686279071973070 / 22121855382088027479183601741333693
    let dR : ℤ → ℝ := fun k =>
      if k = 2 then 440/1241 else if k = 4 then 440/2121 else if k = 6 then 440/3001 else 440/3881
    have hD_inv : ∀ p q, (D p q)⁻¹ = dR (s1K p q) := fun p q => by
      have h1 : D p q = (s1K p q : ℝ) + 361 / 440 := by simp only [D, c0, lam]; ring
      rw [h1]
      rcases s1K_mem p q with h | h | h | h <;> (rw [h]; simp only [dR]; norm_num)
    set f2 : ℝ := c0 / (1 + c0 * (440/2121 + 2*(440/1241) + 2*(440/2121) + 2*(440/3001)))
    set f3 : ℝ := c0 / (1 + c0 * (440/3001 + 3*(440/2121) + 3*(440/3881)))
    have hfilt_count : ∀ (g : Fin 7 → Bool),
        (Finset.univ.filter fun p : Fin 7 => g p = true).card = (List.finRange 7).countP g := fun g => by
      rw [List.countP_eq_length_filter]
      have hset : (Finset.univ.filter fun p : Fin 7 => g p = true) = ((List.finRange 7).filter g).toFinset := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
          List.mem_finRange]
      rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
    have hf_eq : ∀ q : Fin 20,
        c0 / (1 + c0 * ∑ p : Fin 7, dR (s1K p q)) = if normSq (outMode q) = 2 then f2 else f3 := by
      intro q
      have hpart : ∑ p : Fin 7, dR (s1K p q) =
          ((Finset.univ.filter fun p : Fin 7 => (s1K p q == 2) = true).card : ℝ) * (440/1241) +
          ((Finset.univ.filter fun p : Fin 7 => (s1K p q == 4) = true).card : ℝ) * (440/2121) +
          ((Finset.univ.filter fun p : Fin 7 => (s1K p q == 6) = true).card : ℝ) * (440/3001) +
          ((Finset.univ.filter fun p : Fin 7 => (s1K p q == 8) = true).card : ℝ) * (440/3881) := by
        have hall : ∀ p : Fin 7, dR (s1K p q) =
            (if (s1K p q == 2) = true then 440/1241 else 0) +
            (if (s1K p q == 4) = true then 440/2121 else 0) +
            (if (s1K p q == 6) = true then 440/3001 else 0) +
            (if (s1K p q == 8) = true then 440/3881 else 0) := fun p => by
          rcases s1K_mem p q with h | h | h | h <;> (rw [h]; norm_num [dR])
        have hs_it : ∀ (k : ℤ) (v : ℝ),
            ∑ p : Fin 7, (if (s1K p q == k) = true then v else 0) =
            ((Finset.univ.filter fun p : Fin 7 => (s1K p q == k) = true).card : ℝ) * v := fun k v => by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        simp_rw [hall]; simp only [Finset.sum_add_distrib, hs_it]
      rw [hpart]; simp_rw [hfilt_count]
      have hcq := s1_shell_counts q
      by_cases h2 : normSq (outMode q) = 2
      · simp only [h2, ite_true] at hcq ⊢
        have hc1 : (List.finRange 7).countP (fun p => s1K p q == 2) = 2 := (congrArg (fun t => t.1) hcq).symm
        have hc2 : (List.finRange 7).countP (fun p => s1K p q == 4) = 3 := (congrArg (fun t => t.2.1) hcq).symm
        have hc3 : (List.finRange 7).countP (fun p => s1K p q == 6) = 2 := (congrArg (fun t => t.2.2.1) hcq).symm
        have hc4 : (List.finRange 7).countP (fun p => s1K p q == 8) = 0 := (congrArg (fun t => t.2.2.2) hcq).symm
        rw [hc1, hc2, hc3, hc4]; simp only [f2]; norm_num
      · simp only [h2, ite_false] at hcq ⊢
        have hc1 : (List.finRange 7).countP (fun p => s1K p q == 2) = 0 := (congrArg (fun t => t.1) hcq).symm
        have hc2 : (List.finRange 7).countP (fun p => s1K p q == 4) = 3 := (congrArg (fun t => t.2.1) hcq).symm
        have hc3 : (List.finRange 7).countP (fun p => s1K p q == 6) = 1 := (congrArg (fun t => t.2.2.1) hcq).symm
        have hc4 : (List.finRange 7).countP (fun p => s1K p q == 8) = 3 := (congrArg (fun t => t.2.2.2) hcq).symm
        rw [hc1, hc2, hc3, hc4]; simp only [f3]; norm_num
    set dDen : ℝ := 1241 * 2121 * 3001 * 3881
    have hdR_num : ∀ p q, dR (s1K p q) = (440 / dDen) * (d1Num (s1K p q) : ℝ) := fun p q => by
      rcases s1K_mem p q with h | h | h | h <;> (rw [h]; simp only [dR, d1Num, dDen]; norm_num)
    have hsum_fin20 : ∀ g : Fin 20 → ℝ, ∑ q : Fin 20, g q = ((List.finRange 20).map g).sum := fun g => by
      rw [← List.sum_toFinset g (List.nodup_finRange 20)]
      have hset : (Finset.univ : Finset (Fin 20)) = (List.finRange 20).toFinset := by
        ext q; simp only [Finset.mem_univ, List.mem_toFinset, List.mem_finRange]
      rw [hset]
    have hsum_split23 : ∀ g : Fin 20 → ℝ,
        ∑ q : Fin 20, (if normSq (outMode q) = 2 then f2 else f3) * g q =
        f2 * (sh2List.map g).sum + f3 * (sh3List.map g).sum := fun g => by
      have hf2 : (sh2List.map g).sum = ∑ q ∈ Finset.univ.filter (fun q : Fin 20 => normSq (outMode q) = 2), g q := by
        have hs : sh2List = (List.finRange 20).filter (fun q => normSq (outMode q) == 2) := rfl
        rw [hs, ← List.sum_toFinset g ((List.nodup_finRange 20).filter _)]
        congr 1
      have hf3 : (sh3List.map g).sum = ∑ q ∈ Finset.univ.filter (fun q : Fin 20 => normSq (outMode q) ≠ 2), g q := by
        have hs : sh3List = (List.finRange 20).filter (fun q => normSq (outMode q) != 2) := rfl
        rw [hs, ← List.sum_toFinset g ((List.nodup_finRange 20).filter _)]
        congr 1
      rw [hf2, hf3, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin 20 => normSq (outMode q) = 2)]
      congr 1
    have hcast_list : ∀ (l : List (Fin 20)) (g : Fin 20 → ℤ),
        (l.map (fun q => (g q : ℝ))).sum = (((l.map g).sum : ℤ) : ℝ) := fun l g => by
      induction l with | nil => simp | cons a t ih => simp [ih]
    have hval_a0' : c0 - c0 ^ 2 / (-lam) - (c0 ^ 2 * ((440 / dDen) * ((12 * d1Num 4 + 8 * d1Num 6 : ℤ) : ℝ)) -
        c0 ^ 2 * (f2 * ((440 / dDen) ^ 2 * ((12 * d1Num 4 ^ 2 : ℤ) : ℝ)) +
         f3 * ((440 / dDen) ^ 2 * ((8 * d1Num 6 ^ 2 : ℤ) : ℝ)))) = a0 := by
      norm_num [c0, lam, f2, f3, a0, d1Num, dDen]
    have hval_b0' : 0 - c0 ^ 2 / (-lam) - (c0 ^ 2 * 0 - c0 ^ 2 * (
        f2 * ((440 / dDen) ^ 2 * ((4 * d1Num 4 * (d1Num 2 + d1Num 4 + d1Num 6) : ℤ) : ℝ)) +
        f3 * ((440 / dDen) ^ 2 * ((4 * d1Num 6 * (d1Num 4 + d1Num 8) : ℤ) : ℝ)))) = b0 := by
      norm_num [c0, lam, f2, f3, b0, d1Num, dDen]
    have hval_d1' : c0 - c0 ^ 2 / (-lam) - (c0 ^ 2 * ((440 / dDen) * ((4 * d1Num 2 + 8 * d1Num 4 + 4 * d1Num 6 + 4 * d1Num 8 : ℤ) : ℝ)) -
        c0 ^ 2 * (f2 * ((440 / dDen) ^ 2 * ((4 * (d1Num 2 ^ 2 + d1Num 4 ^ 2 + d1Num 6 ^ 2) : ℤ) : ℝ)) +
         f3 * ((440 / dDen) ^ 2 * ((4 * (d1Num 4 ^ 2 + d1Num 8 ^ 2) : ℤ) : ℝ)))) = d1 := by
      norm_num [c0, lam, f2, f3, d1, d1Num, dDen]
    have hval_opp' : 0 - c0 ^ 2 / (-lam) - (c0 ^ 2 * 0 - c0 ^ 2 * (
        f2 * ((440 / dDen) ^ 2 * ((8 * d1Num 2 * d1Num 6 + 4 * d1Num 4 ^ 2 : ℤ) : ℝ)) +
        f3 * ((440 / dDen) ^ 2 * ((8 * d1Num 4 * d1Num 8 : ℤ) : ℝ)))) = eopp := by
      norm_num [c0, lam, f2, f3, eopp, d1Num, dDen]
    have hval_orth' : 0 - c0 ^ 2 / (-lam) - (c0 ^ 2 * 0 - c0 ^ 2 * (
        f2 * ((440 / dDen) ^ 2 * (((d1Num 2 + 2 * d1Num 4 + d1Num 6) ^ 2 - 4 * d1Num 4 ^ 2 : ℤ) : ℝ)) +
        f3 * ((440 / dDen) ^ 2 * ((2 * (d1Num 4 + d1Num 8) ^ 2 : ℤ) : ℝ)))) = eorth := by
      norm_num [c0, lam, f2, f3, eorth, d1Num, dDen]
    have hcoef : ∀ i j : Fin 7,
        ((if i = j then c0 else 0) - c0 ^ 2 / (-lam) -
        ∑ q : Fin 20, c0 ^ 2 * ((if i = j then (D i q)⁻¹ else 0) -
          (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * ((D i q)⁻¹ * (D j q)⁻¹))) =
        (if i = 3 ∧ j = 3 then a0
         else if (i = 3 ∧ j ≠ 3) ∨ (i ≠ 3 ∧ j = 3) then b0
         else if i = j then d1
         else if i.val + j.val = 6 then eopp
         else eorth) := by
      intro i j
      simp_rw [hD_inv, hf_eq]
      have hsep : ∑ q : Fin 20, c0 ^ 2 * ((if i = j then dR (s1K i q) else 0) -
            (if normSq (outMode q) = 2 then f2 else f3) * (dR (s1K i q) * dR (s1K j q))) =
          c0 ^ 2 * (if i = j then ∑ q : Fin 20, dR (s1K i q) else 0) -
          c0 ^ 2 * ∑ q : Fin 20, (if normSq (outMode q) = 2 then f2 else f3) * (dR (s1K i q) * dR (s1K j q)) := by
        calc ∑ q : Fin 20, c0 ^ 2 * ((if i = j then dR (s1K i q) else 0) -
              (if normSq (outMode q) = 2 then f2 else f3) * (dR (s1K i q) * dR (s1K j q)))
            = ∑ q : Fin 20, (c0 ^ 2 * (if i = j then dR (s1K i q) else 0) -
              c0 ^ 2 * ((if normSq (outMode q) = 2 then f2 else f3) * (dR (s1K i q) * dR (s1K j q)))) :=
              Finset.sum_congr rfl (fun _ _ => mul_sub _ _ _)
          _ = (∑ q : Fin 20, c0 ^ 2 * (if i = j then dR (s1K i q) else 0)) -
              ∑ q : Fin 20, c0 ^ 2 * ((if normSq (outMode q) = 2 then f2 else f3) * (dR (s1K i q) * dR (s1K j q))) :=
              Finset.sum_sub_distrib _ _
          _ = _ := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              by_cases hij : i = j
              · simp only [hij, ite_true]
              · simp only [hij, ite_false, Finset.sum_const_zero]
      rw [hsep, hsum_split23]
      have hd_sum : ∑ q : Fin 20, dR (s1K i q) =
          (440 / dDen) * ((((List.finRange 20).map (fun q => d1Num (s1K i q))).sum : ℤ) : ℝ) := by
        simp_rw [hdR_num]; rw [← Finset.mul_sum, hsum_fin20, hcast_list]
      have hdd_sum : ∀ l : List (Fin 20), (l.map (fun q => dR (s1K i q) * dR (s1K j q))).sum =
          (440 / dDen) ^ 2 * (((l.map (fun q => d1Num (s1K i q) * d1Num (s1K j q))).sum : ℤ) : ℝ) := fun l => by
        have hrew : ∀ q, dR (s1K i q) * dR (s1K j q) = (440 / dDen) ^ 2 * ((d1Num (s1K i q) * d1Num (s1K j q) : ℤ) : ℝ) :=
          fun q => by rw [hdR_num, hdR_num]; push_cast; ring
        induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, hrew a, ih, Int.cast_add]; ring
      rw [hd_sum, hdd_sum sh2List, hdd_sum sh3List, s1_sum_d_eq i, s1_sum_dd2_eq i j, s1_sum_dd3_eq i j]
      by_cases h1 : i = 3 ∧ j = 3
      · rcases h1 with ⟨rfl, rfl⟩; simp only [ite_true, and_self]; exact hval_a0'
      · by_cases h2 : (i = 3 ∧ j ≠ 3) ∨ (i ≠ 3 ∧ j = 3)
        · have hij : i ≠ j := by rcases h2 with ⟨rfl, h⟩ | ⟨h, rfl⟩ <;> [exact h.symm; exact h]
          simp only [h1, h2, hij, ite_true, ite_false]; exact hval_b0'
        · by_cases h3 : i = j
          · subst h3
            have hi3 : i ≠ 3 := fun h => h1 ⟨h, h⟩
            simp only [hi3, false_and, and_false, or_self, ite_true, ite_false]; exact hval_d1'
          · by_cases h4 : i.val + j.val = 6
            · simp only [h1, h2, h3, h4, ite_true, ite_false]; exact hval_opp'
            · simp only [h1, h2, h3, h4, ite_false]; exact hval_orth'
    have h7x7 :
        c0 * ∑ p : Fin 7, φ p ^ 2 - (c0 ^ 2 / (-lam)) * (∑ p : Fin 7, φ p) ^ 2 -
        ∑ q : Fin 20, c0 ^ 2 * ((∑ p : Fin 7, (D p q)⁻¹ * φ p ^ 2) -
          (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * (∑ p : Fin 7, (D p q)⁻¹ * φ p) ^ 2) =
        a0 * φ 3 ^ 2 +
        2 * b0 * φ 3 * (φ 0 + φ 1 + φ 2 + φ 4 + φ 5 + φ 6) +
        d1 * (φ 0 ^ 2 + φ 1 ^ 2 + φ 2 ^ 2 + φ 4 ^ 2 + φ 5 ^ 2 + φ 6 ^ 2) +
        2 * eopp * (φ 0 * φ 6 + φ 1 * φ 5 + φ 2 * φ 4) +
        2 * eorth * ((φ 0 + φ 6) * (φ 1 + φ 5) + (φ 0 + φ 6) * (φ 2 + φ 4) + (φ 1 + φ 5) * (φ 2 + φ 4)) := by
      have hdiag1 : ∀ f : Fin 7 → ℝ, ∑ p : Fin 7, f p * φ p ^ 2 =
          ∑ i : Fin 7, ∑ j : Fin 7, (if i = j then f i else 0) * (φ i * φ j) := fun f => by
        apply Finset.sum_congr rfl; intro i _
        trans ∑ j : Fin 7, if i = j then f i * (φ i * φ j) else 0
        · rw [Finset.sum_ite_eq]; simp [sq]
        · apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      have hsq1 : ∀ f : Fin 7 → ℝ, (∑ p : Fin 7, f p * φ p) ^ 2 =
          ∑ i : Fin 7, ∑ j : Fin 7, (f i * f j) * (φ i * φ j) := fun f => by
        rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have h1 : c0 * ∑ p : Fin 7, φ p ^ 2 =
          ∑ i : Fin 7, ∑ j : Fin 7, (if i = j then c0 else 0) * (φ i * φ j) := by
        rw [Finset.mul_sum]; simpa using hdiag1 (fun _ => c0)
      have h2 : (c0 ^ 2 / (-lam)) * (∑ p : Fin 7, φ p) ^ 2 =
          ∑ i : Fin 7, ∑ j : Fin 7, (c0 ^ 2 / (-lam)) * (φ i * φ j) := by
        have := hsq1 (fun _ => 1); simp at this
        rw [this, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      have h3 : ∑ q : Fin 20, c0 ^ 2 * ((∑ p : Fin 7, (D p q)⁻¹ * φ p ^ 2) -
          (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * (∑ p : Fin 7, (D p q)⁻¹ * φ p) ^ 2) =
          ∑ i : Fin 7, ∑ j : Fin 7, (∑ q : Fin 20, c0 ^ 2 * ((if i = j then (D i q)⁻¹ else 0) -
            (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * ((D i q)⁻¹ * (D j q)⁻¹))) * (φ i * φ j) := by
        calc _ = ∑ q : Fin 20, ∑ i : Fin 7, ∑ j : Fin 7,
                c0 ^ 2 * ((if i = j then (D i q)⁻¹ else 0) -
                  (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * ((D i q)⁻¹ * (D j q)⁻¹)) * (φ i * φ j) := by
              apply Finset.sum_congr rfl; intro q _
              rw [hdiag1 (fun p => (D p q)⁻¹), hsq1 (fun p => (D p q)⁻¹)]
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = _ := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
              rw [Finset.sum_mul]
      rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      trans ∑ i : Fin 7, ∑ j : Fin 7,
          ((if i = j then c0 else 0) - c0 ^ 2 / (-lam) -
            ∑ q : Fin 20, c0 ^ 2 * ((if i = j then (D i q)⁻¹ else 0) -
              (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * ((D i q)⁻¹ * (D j q)⁻¹))) * (φ i * φ j)
      · apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      · simp_rw [hcoef]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
          Fin.ext_iff, ite_true]
        norm_num
        ring
    have hpsd := fiveInv_psd (a0 := a0) (b0 := b0) (d1 := d1) (eopp := eopp) (eorth := eorth) φ
      (by norm_num [a0]) (by norm_num [d1, eopp]) (by norm_num [d1, eopp, eorth])
      (by norm_num [a0, b0, d1, eopp, eorth])
    rw [Finset.sum_neg_distrib] at hq_sum
    have hstep1 : 0 ≤ c0 * ∑ p : Fin 7, φ p ^ 2 - (c0 ^ 2 / (-lam)) * (∑ p : Fin 7, φ p) ^ 2 -
        ∑ q : Fin 20, c0 ^ 2 * ((∑ p : Fin 7, (D p q)⁻¹ * φ p ^ 2) -
          (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * (∑ p : Fin 7, (D p q)⁻¹ * φ p) ^ 2) := by
      rw [h7x7]; exact hpsd
    have hq_sum' : -(∑ q : Fin 20, c0 ^ 2 * ((∑ p : Fin 7, (D p q)⁻¹ * φ p ^ 2) -
          (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * (∑ p : Fin 7, (D p q)⁻¹ * φ p) ^ 2)) ≤
        ∑ q : Fin 20, ((∑ p : Fin 7, D p q * x p q ^ 2) + c0 * (∑ p : Fin 7, x p q) ^ 2 -
          2 * c0 * ∑ p : Fin 7, φ p * x p q) := by
      simpa only [] using hq_sum
    have hpsi0_sq' : -(c0 ^ 2 / -lam * (∑ p : Fin 7, φ p) ^ 2) ≤
        -lam * ψ (mkS0T 1) ^ 2 - 2 * c0 * ψ (mkS0T 1) * (∑ p : Fin 7, φ p) := by
      have : -(c0 ^ 2 / -lam) * (∑ p : Fin 7, φ p) ^ 2 = -(c0 ^ 2 / -lam * (∑ p : Fin 7, φ p) ^ 2) := by ring
      linarith [hpsi0_sq]
    have hcomb := add_le_add hpsi0_sq' hq_sum'
    have hcomb3 :
        -(c0 ^ 2 / -lam * (∑ p : Fin 7, φ p) ^ 2) +
        -(∑ q : Fin 20, c0 ^ 2 * ((∑ p : Fin 7, (D p q)⁻¹ * φ p ^ 2) -
          (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * (∑ p : Fin 7, (D p q)⁻¹ * φ p) ^ 2)) +
        c0 * ∑ p : Fin 7, φ p ^ 2 ≤
        -lam * ψ (mkS0T 1) ^ 2 - 2 * c0 * ψ (mkS0T 1) * (∑ p : Fin 7, φ p) +
        (∑ q : Fin 20, ((∑ p : Fin 7, D p q * x p q ^ 2) + c0 * (∑ p : Fin 7, x p q) ^ 2 -
          2 * c0 * ∑ p : Fin 7, φ p * x p q)) +
        c0 * ∑ p : Fin 7, φ p ^ 2 :=
      add_le_add hcomb le_rfl
    have heq_l : -(c0 ^ 2 / -lam * (∑ p : Fin 7, φ p) ^ 2) +
        -(∑ q : Fin 20, c0 ^ 2 * ((∑ p : Fin 7, (D p q)⁻¹ * φ p ^ 2) -
          (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * (∑ p : Fin 7, (D p q)⁻¹ * φ p) ^ 2)) +
        c0 * ∑ p : Fin 7, φ p ^ 2 =
        c0 * ∑ p : Fin 7, φ p ^ 2 - (c0 ^ 2 / -lam) * (∑ p : Fin 7, φ p) ^ 2 -
        ∑ q : Fin 20, c0 ^ 2 * ((∑ p : Fin 7, (D p q)⁻¹ * φ p ^ 2) -
          (c0 / (1 + c0 * ∑ p : Fin 7, (D p q)⁻¹)) * (∑ p : Fin 7, (D p q)⁻¹ * φ p) ^ 2) := by ring
    exact le_trans hstep1 (by rwa [heq_l] at hcomb3)
  · -- Upper bound witness (tiny 2-digit integers!)
    classical
    set w : TrialVector 1 := fun S =>
      if S = mkS0T 1 then (351 : ℝ)
      else ∑ p : Fin 7, ∑ q : Fin 20,
        if S = mkS1T 1 le_rfl p q then
          removeSign fermiSea (s0Mode p) * removeSign (mkS1T 1 le_rfl p q).val (outMode q) * (n1WitnessVal p q : ℝ)
        else 0
    have hch := rayleigh_eq_chevy_1 w
    dsimp only at hch
    have hw0 : w (mkS0T 1) = 351 := by simp [w]
    have hwx : ∀ p q,
        removeSign fermiSea (s0Mode p) * removeSign (mkS1T 1 le_rfl p q).val (outMode q) * w (mkS1T 1 le_rfl p q) =
        (n1WitnessVal p q : ℝ) := fun p q => by
      have hw1 : w (mkS1T 1 le_rfl p q) =
          removeSign fermiSea (s0Mode p) * removeSign (mkS1T 1 le_rfl p q).val (outMode q) * (n1WitnessVal p q : ℝ) := by
        simp only [w, (mkS0T_ne_mkS1T le_rfl p q).symm, ite_false]
        trans ∑ p' : Fin 7, ∑ q' : Fin 20, if p' = p ∧ q' = q then
            removeSign fermiSea (s0Mode p') * removeSign (mkS1T 1 le_rfl p' q').val (outMode q') * (n1WitnessVal p' q' : ℝ)
          else 0
        · apply Finset.sum_congr rfl; intro p' _
          apply Finset.sum_congr rfl; intro q' _
          have heq : mkS1T 1 le_rfl p q = mkS1T 1 le_rfl p' q' ↔ p' = p ∧ q' = q := by
            constructor
            · intro h; exact ⟨(mkS1T_inj le_rfl h).1.symm, (mkS1T_inj le_rfl h).2.symm⟩
            · rintro ⟨rfl, rfl⟩; rfl
          simp [heq]
        · trans ∑ p' : Fin 7, if p' = p then
              removeSign fermiSea (s0Mode p') * removeSign (mkS1T 1 le_rfl p' q).val (outMode q) * (n1WitnessVal p' q : ℝ)
            else 0
          · apply Finset.sum_congr rfl; intro p' _
            by_cases hp' : p' = p
            · subst hp'; simp [Finset.sum_ite_eq']
            · simp only [hp', false_and, ite_false, Finset.sum_const_zero]
          · simp [Finset.sum_ite_eq']
      rw [hw1]
      calc _ = (removeSign fermiSea (s0Mode p) ^ 2) * (removeSign (mkS1T 1 le_rfl p q).val (outMode q) ^ 2) * (n1WitnessVal p q : ℝ) := by ring
        _ = (n1WitnessVal p q : ℝ) := by rw [removeSign_sq, removeSign_sq]; ring
    apply rayleigh_of_unnorm w (-1773 / 1000)
    · rw [hch.1, hw0]; simp_rw [hwx]
      have : 0 ≤ ∑ p : Fin 7, ∑ q : Fin 20, (n1WitnessVal p q : ℝ) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      linarith
    · rw [hch.1, hw0]
      change rayleighForm w ≤ _
      rw [hch.2, hw0]
      simp_rw [hwx]
      set N1Z : ℤ := 351 ^ 2 + ∑ p : Fin 7, ∑ q : Fin 20, n1WitnessVal p q ^ 2
      set KE1Z : ℤ := ∑ p : Fin 7, ∑ q : Fin 20, s1K p q * n1WitnessVal p q ^ 2
      set Q1Z : ℤ := ∑ q : Fin 20, (∑ p : Fin 7, n1WitnessVal p q) ^ 2
      set P1Z : ℤ := ∑ p : Fin 7, (351 + ∑ q : Fin 20, n1WitnessVal p q) ^ 2
      have hcastL :
          (∑ p : Fin 7, ∑ q : Fin 20, ((s1K p q : ℝ) - 7 * c0) * (n1WitnessVal p q : ℝ) ^ 2) +
          c0 * (∑ q : Fin 20, (∑ p : Fin 7, (n1WitnessVal p q : ℝ)) ^ 2) -
          c0 * (∑ p : Fin 7, (351 + ∑ q : Fin 20, (n1WitnessVal p q : ℝ)) ^ 2) =
          ((22 * KE1Z - 21 * (N1Z - 351 ^ 2) + 3 * (Q1Z - P1Z) : ℤ) : ℝ) / 22 := by
        simp only [N1Z, KE1Z, Q1Z, P1Z, c0]; push_cast
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      have hcastR : (351 : ℝ) ^ 2 + ∑ p : Fin 7, ∑ q : Fin 20, (n1WitnessVal p q : ℝ) ^ 2 = (N1Z : ℝ) := by
        simp only [N1Z]; push_cast; norm_num
      rw [hcastL, hcastR]
      have hineq : (1000 * (22 * KE1Z - 21 * (N1Z - 351 ^ 2) + 3 * (Q1Z - P1Z)) : ℝ) ≤
          ((-1773 * (22 * N1Z) : ℤ) : ℝ) := by exact_mod_cast n1_witness_ineq
      push_cast at hineq; norm_num at hineq ⊢; linarith

set_option maxRecDepth 8192

set_option maxHeartbeats 400000

namespace FastM

def intBle (a b : Int) : Bool := match b - a with | Int.ofNat _ => true | Int.negSucc _ => false
def intBeq (a b : Int) : Bool := match b - a with | Int.ofNat 0 => true | _ => false
def sgnS0 (i : Nat) : Int := match i with | 0 => 1 | 1 => (-1 : Int) | 2 => 1 | 3 => (-1 : Int) | 4 => 1 | 5 => (-1 : Int) | _ => 1
def s0At (i : Nat) : Nat := match i with | 0 => 4 | 1 => 10 | 2 => 12 | 3 => 13 | 4 => 14 | 5 => 16 | _ => 22
def e0At (i : Nat) : Int := match i with | 0 => 128 | 1 => (-128 : Int) | 2 => 128 | 3 => (-113 : Int) | 4 => 128 | 5 => (-128 : Int) | _ => 128
def s0NatsM : List Nat := [4, 10, 12, 13, 14, 16, 22]
def outNatsM : List Nat := [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26]
def momX (k : Nat) : Int := (Int.ofNat (k % 3)) - 1
def momY (k : Nat) : Int := (Int.ofNat ((k / 3) % 3)) - 1
def momZ (k : Nat) : Int := (Int.ofNat ((k / 9) % 3)) - 1
def normSqM (k : Nat) : Nat := ((momX k) * (momX k) + (momY k) * (momY k) + (momZ k) * (momZ k)).toNat
def dotM (a b : Nat) : Nat := (momX a * momX b + momY a * momY b + momZ a * momZ b + 3).toNat
def ohNatM (g k : Nat) : Nat :=
  match g with
  | 0 => (match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 15 | 16 => 16 | 17 => 17 | 18 => 18 | 19 => 19 | 20 => 20 | 21 => 21 | 22 => 22 | 23 => 23 | 24 => 24 | 25 => 25 | _ => 26)
  | 1 => (match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 5 | 4 => 4 | 5 => 3 | 6 => 8 | 7 => 7 | 8 => 6 | 9 => 11 | 10 => 10 | 11 => 9 | 12 => 14 | 13 => 13 | 14 => 12 | 15 => 17 | 16 => 16 | 17 => 15 | 18 => 20 | 19 => 19 | 20 => 18 | 21 => 23 | 22 => 22 | 23 => 21 | 24 => 26 | 25 => 25 | _ => 24)
  | 2 => (match k with | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 15 | 10 => 16 | 11 => 17 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 9 | 16 => 10 | 17 => 11 | 18 => 24 | 19 => 25 | 20 => 26 | 21 => 21 | 22 => 22 | 23 => 23 | 24 => 18 | 25 => 19 | _ => 20)
  | 3 => (match k with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | 6 => 2 | 7 => 1 | 8 => 0 | 9 => 17 | 10 => 16 | 11 => 15 | 12 => 14 | 13 => 13 | 14 => 12 | 15 => 11 | 16 => 10 | 17 => 9 | 18 => 26 | 19 => 25 | 20 => 24 | 21 => 23 | 22 => 22 | 23 => 21 | 24 => 20 | 25 => 19 | _ => 18)
  | 4 => (match k with | 0 => 18 | 1 => 19 | 2 => 20 | 3 => 21 | 4 => 22 | 5 => 23 | 6 => 24 | 7 => 25 | 8 => 26 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 15 | 16 => 16 | 17 => 17 | 18 => 0 | 19 => 1 | 20 => 2 | 21 => 3 | 22 => 4 | 23 => 5 | 24 => 6 | 25 => 7 | _ => 8)
  | 5 => (match k with | 0 => 20 | 1 => 19 | 2 => 18 | 3 => 23 | 4 => 22 | 5 => 21 | 6 => 26 | 7 => 25 | 8 => 24 | 9 => 11 | 10 => 10 | 11 => 9 | 12 => 14 | 13 => 13 | 14 => 12 | 15 => 17 | 16 => 16 | 17 => 15 | 18 => 2 | 19 => 1 | 20 => 0 | 21 => 5 | 22 => 4 | 23 => 3 | 24 => 8 | 25 => 7 | _ => 6)
  | 6 => (match k with | 0 => 24 | 1 => 25 | 2 => 26 | 3 => 21 | 4 => 22 | 5 => 23 | 6 => 18 | 7 => 19 | 8 => 20 | 9 => 15 | 10 => 16 | 11 => 17 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 9 | 16 => 10 | 17 => 11 | 18 => 6 | 19 => 7 | 20 => 8 | 21 => 3 | 22 => 4 | 23 => 5 | 24 => 0 | 25 => 1 | _ => 2)
  | 7 => (match k with | 0 => 26 | 1 => 25 | 2 => 24 | 3 => 23 | 4 => 22 | 5 => 21 | 6 => 20 | 7 => 19 | 8 => 18 | 9 => 17 | 10 => 16 | 11 => 15 | 12 => 14 | 13 => 13 | 14 => 12 | 15 => 11 | 16 => 10 | 17 => 9 | 18 => 8 | 19 => 7 | 20 => 6 | 21 => 5 | 22 => 4 | 23 => 3 | 24 => 2 | 25 => 1 | _ => 0)
  | 8 => (match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 9 | 4 => 10 | 5 => 11 | 6 => 18 | 7 => 19 | 8 => 20 | 9 => 3 | 10 => 4 | 11 => 5 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 21 | 16 => 22 | 17 => 23 | 18 => 6 | 19 => 7 | 20 => 8 | 21 => 15 | 22 => 16 | 23 => 17 | 24 => 24 | 25 => 25 | _ => 26)
  | 9 => (match k with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 11 | 4 => 10 | 5 => 9 | 6 => 20 | 7 => 19 | 8 => 18 | 9 => 5 | 10 => 4 | 11 => 3 | 12 => 14 | 13 => 13 | 14 => 12 | 15 => 23 | 16 => 22 | 17 => 21 | 18 => 8 | 19 => 7 | 20 => 6 | 21 => 17 | 22 => 16 | 23 => 15 | 24 => 26 | 25 => 25 | _ => 24)
  | 10 => (match k with | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 15 | 4 => 16 | 5 => 17 | 6 => 24 | 7 => 25 | 8 => 26 | 9 => 3 | 10 => 4 | 11 => 5 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 21 | 16 => 22 | 17 => 23 | 18 => 0 | 19 => 1 | 20 => 2 | 21 => 9 | 22 => 10 | 23 => 11 | 24 => 18 | 25 => 19 | _ => 20)
  | 11 => (match k with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 17 | 4 => 16 | 5 => 15 | 6 => 26 | 7 => 25 | 8 => 24 | 9 => 5 | 10 => 4 | 11 => 3 | 12 => 14 | 13 => 13 | 14 => 12 | 15 => 23 | 16 => 22 | 17 => 21 | 18 => 2 | 19 => 1 | 20 => 0 | 21 => 11 | 22 => 10 | 23 => 9 | 24 => 20 | 25 => 19 | _ => 18)
  | 12 => (match k with | 0 => 18 | 1 => 19 | 2 => 20 | 3 => 9 | 4 => 10 | 5 => 11 | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 21 | 10 => 22 | 11 => 23 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 3 | 16 => 4 | 17 => 5 | 18 => 24 | 19 => 25 | 20 => 26 | 21 => 15 | 22 => 16 | 23 => 17 | 24 => 6 | 25 => 7 | _ => 8)
  | 13 => (match k with | 0 => 20 | 1 => 19 | 2 => 18 | 3 => 11 | 4 => 10 | 5 => 9 | 6 => 2 | 7 => 1 | 8 => 0 | 9 => 23 | 10 => 22 | 11 => 21 | 12 => 14 | 13 => 13 | 14 => 12 | 15 => 5 | 16 => 4 | 17 => 3 | 18 => 26 | 19 => 25 | 20 => 24 | 21 => 17 | 22 => 16 | 23 => 15 | 24 => 8 | 25 => 7 | _ => 6)
  | 14 => (match k with | 0 => 24 | 1 => 25 | 2 => 26 | 3 => 15 | 4 => 16 | 5 => 17 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 21 | 10 => 22 | 11 => 23 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 3 | 16 => 4 | 17 => 5 | 18 => 18 | 19 => 19 | 20 => 20 | 21 => 9 | 22 => 10 | 23 => 11 | 24 => 0 | 25 => 1 | _ => 2)
  | 15 => (match k with | 0 => 26 | 1 => 25 | 2 => 24 | 3 => 17 | 4 => 16 | 5 => 15 | 6 => 8 | 7 => 7 | 8 => 6 | 9 => 23 | 10 => 22 | 11 => 21 | 12 => 14 | 13 => 13 | 14 => 12 | 15 => 5 | 16 => 4 | 17 => 3 | 18 => 20 | 19 => 19 | 20 => 18 | 21 => 11 | 22 => 10 | 23 => 9 | 24 => 2 | 25 => 1 | _ => 0)
  | 16 => (match k with | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 1 | 4 => 4 | 5 => 7 | 6 => 2 | 7 => 5 | 8 => 8 | 9 => 9 | 10 => 12 | 11 => 15 | 12 => 10 | 13 => 13 | 14 => 16 | 15 => 11 | 16 => 14 | 17 => 17 | 18 => 18 | 19 => 21 | 20 => 24 | 21 => 19 | 22 => 22 | 23 => 25 | 24 => 20 | 25 => 23 | _ => 26)
  | 17 => (match k with | 0 => 2 | 1 => 5 | 2 => 8 | 3 => 1 | 4 => 4 | 5 => 7 | 6 => 0 | 7 => 3 | 8 => 6 | 9 => 11 | 10 => 14 | 11 => 17 | 12 => 10 | 13 => 13 | 14 => 16 | 15 => 9 | 16 => 12 | 17 => 15 | 18 => 20 | 19 => 23 | 20 => 26 | 21 => 19 | 22 => 22 | 23 => 25 | 24 => 18 | 25 => 21 | _ => 24)
  | 18 => (match k with | 0 => 6 | 1 => 3 | 2 => 0 | 3 => 7 | 4 => 4 | 5 => 1 | 6 => 8 | 7 => 5 | 8 => 2 | 9 => 15 | 10 => 12 | 11 => 9 | 12 => 16 | 13 => 13 | 14 => 10 | 15 => 17 | 16 => 14 | 17 => 11 | 18 => 24 | 19 => 21 | 20 => 18 | 21 => 25 | 22 => 22 | 23 => 19 | 24 => 26 | 25 => 23 | _ => 20)
  | 19 => (match k with | 0 => 8 | 1 => 5 | 2 => 2 | 3 => 7 | 4 => 4 | 5 => 1 | 6 => 6 | 7 => 3 | 8 => 0 | 9 => 17 | 10 => 14 | 11 => 11 | 12 => 16 | 13 => 13 | 14 => 10 | 15 => 15 | 16 => 12 | 17 => 9 | 18 => 26 | 19 => 23 | 20 => 20 | 21 => 25 | 22 => 22 | 23 => 19 | 24 => 24 | 25 => 21 | _ => 18)
  | 20 => (match k with | 0 => 18 | 1 => 21 | 2 => 24 | 3 => 19 | 4 => 22 | 5 => 25 | 6 => 20 | 7 => 23 | 8 => 26 | 9 => 9 | 10 => 12 | 11 => 15 | 12 => 10 | 13 => 13 | 14 => 16 | 15 => 11 | 16 => 14 | 17 => 17 | 18 => 0 | 19 => 3 | 20 => 6 | 21 => 1 | 22 => 4 | 23 => 7 | 24 => 2 | 25 => 5 | _ => 8)
  | 21 => (match k with | 0 => 20 | 1 => 23 | 2 => 26 | 3 => 19 | 4 => 22 | 5 => 25 | 6 => 18 | 7 => 21 | 8 => 24 | 9 => 11 | 10 => 14 | 11 => 17 | 12 => 10 | 13 => 13 | 14 => 16 | 15 => 9 | 16 => 12 | 17 => 15 | 18 => 2 | 19 => 5 | 20 => 8 | 21 => 1 | 22 => 4 | 23 => 7 | 24 => 0 | 25 => 3 | _ => 6)
  | 22 => (match k with | 0 => 24 | 1 => 21 | 2 => 18 | 3 => 25 | 4 => 22 | 5 => 19 | 6 => 26 | 7 => 23 | 8 => 20 | 9 => 15 | 10 => 12 | 11 => 9 | 12 => 16 | 13 => 13 | 14 => 10 | 15 => 17 | 16 => 14 | 17 => 11 | 18 => 6 | 19 => 3 | 20 => 0 | 21 => 7 | 22 => 4 | 23 => 1 | 24 => 8 | 25 => 5 | _ => 2)
  | 23 => (match k with | 0 => 26 | 1 => 23 | 2 => 20 | 3 => 25 | 4 => 22 | 5 => 19 | 6 => 24 | 7 => 21 | 8 => 18 | 9 => 17 | 10 => 14 | 11 => 11 | 12 => 16 | 13 => 13 | 14 => 10 | 15 => 15 | 16 => 12 | 17 => 9 | 18 => 8 | 19 => 5 | 20 => 2 | 21 => 7 | 22 => 4 | 23 => 1 | 24 => 6 | 25 => 3 | _ => 0)
  | 24 => (match k with | 0 => 0 | 1 => 9 | 2 => 18 | 3 => 1 | 4 => 10 | 5 => 19 | 6 => 2 | 7 => 11 | 8 => 20 | 9 => 3 | 10 => 12 | 11 => 21 | 12 => 4 | 13 => 13 | 14 => 22 | 15 => 5 | 16 => 14 | 17 => 23 | 18 => 6 | 19 => 15 | 20 => 24 | 21 => 7 | 22 => 16 | 23 => 25 | 24 => 8 | 25 => 17 | _ => 26)
  | 25 => (match k with | 0 => 2 | 1 => 11 | 2 => 20 | 3 => 1 | 4 => 10 | 5 => 19 | 6 => 0 | 7 => 9 | 8 => 18 | 9 => 5 | 10 => 14 | 11 => 23 | 12 => 4 | 13 => 13 | 14 => 22 | 15 => 3 | 16 => 12 | 17 => 21 | 18 => 8 | 19 => 17 | 20 => 26 | 21 => 7 | 22 => 16 | 23 => 25 | 24 => 6 | 25 => 15 | _ => 24)
  | 26 => (match k with | 0 => 6 | 1 => 15 | 2 => 24 | 3 => 7 | 4 => 16 | 5 => 25 | 6 => 8 | 7 => 17 | 8 => 26 | 9 => 3 | 10 => 12 | 11 => 21 | 12 => 4 | 13 => 13 | 14 => 22 | 15 => 5 | 16 => 14 | 17 => 23 | 18 => 0 | 19 => 9 | 20 => 18 | 21 => 1 | 22 => 10 | 23 => 19 | 24 => 2 | 25 => 11 | _ => 20)
  | 27 => (match k with | 0 => 8 | 1 => 17 | 2 => 26 | 3 => 7 | 4 => 16 | 5 => 25 | 6 => 6 | 7 => 15 | 8 => 24 | 9 => 5 | 10 => 14 | 11 => 23 | 12 => 4 | 13 => 13 | 14 => 22 | 15 => 3 | 16 => 12 | 17 => 21 | 18 => 2 | 19 => 11 | 20 => 20 | 21 => 1 | 22 => 10 | 23 => 19 | 24 => 0 | 25 => 9 | _ => 18)
  | 28 => (match k with | 0 => 18 | 1 => 9 | 2 => 0 | 3 => 19 | 4 => 10 | 5 => 1 | 6 => 20 | 7 => 11 | 8 => 2 | 9 => 21 | 10 => 12 | 11 => 3 | 12 => 22 | 13 => 13 | 14 => 4 | 15 => 23 | 16 => 14 | 17 => 5 | 18 => 24 | 19 => 15 | 20 => 6 | 21 => 25 | 22 => 16 | 23 => 7 | 24 => 26 | 25 => 17 | _ => 8)
  | 29 => (match k with | 0 => 20 | 1 => 11 | 2 => 2 | 3 => 19 | 4 => 10 | 5 => 1 | 6 => 18 | 7 => 9 | 8 => 0 | 9 => 23 | 10 => 14 | 11 => 5 | 12 => 22 | 13 => 13 | 14 => 4 | 15 => 21 | 16 => 12 | 17 => 3 | 18 => 26 | 19 => 17 | 20 => 8 | 21 => 25 | 22 => 16 | 23 => 7 | 24 => 24 | 25 => 15 | _ => 6)
  | 30 => (match k with | 0 => 24 | 1 => 15 | 2 => 6 | 3 => 25 | 4 => 16 | 5 => 7 | 6 => 26 | 7 => 17 | 8 => 8 | 9 => 21 | 10 => 12 | 11 => 3 | 12 => 22 | 13 => 13 | 14 => 4 | 15 => 23 | 16 => 14 | 17 => 5 | 18 => 18 | 19 => 9 | 20 => 0 | 21 => 19 | 22 => 10 | 23 => 1 | 24 => 20 | 25 => 11 | _ => 2)
  | 31 => (match k with | 0 => 26 | 1 => 17 | 2 => 8 | 3 => 25 | 4 => 16 | 5 => 7 | 6 => 24 | 7 => 15 | 8 => 6 | 9 => 23 | 10 => 14 | 11 => 5 | 12 => 22 | 13 => 13 | 14 => 4 | 15 => 21 | 16 => 12 | 17 => 3 | 18 => 20 | 19 => 11 | 20 => 2 | 21 => 19 | 22 => 10 | 23 => 1 | 24 => 18 | 25 => 9 | _ => 0)
  | 32 => (match k with | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 9 | 4 => 12 | 5 => 15 | 6 => 18 | 7 => 21 | 8 => 24 | 9 => 1 | 10 => 4 | 11 => 7 | 12 => 10 | 13 => 13 | 14 => 16 | 15 => 19 | 16 => 22 | 17 => 25 | 18 => 2 | 19 => 5 | 20 => 8 | 21 => 11 | 22 => 14 | 23 => 17 | 24 => 20 | 25 => 23 | _ => 26)
  | 33 => (match k with | 0 => 2 | 1 => 5 | 2 => 8 | 3 => 11 | 4 => 14 | 5 => 17 | 6 => 20 | 7 => 23 | 8 => 26 | 9 => 1 | 10 => 4 | 11 => 7 | 12 => 10 | 13 => 13 | 14 => 16 | 15 => 19 | 16 => 22 | 17 => 25 | 18 => 0 | 19 => 3 | 20 => 6 | 21 => 9 | 22 => 12 | 23 => 15 | 24 => 18 | 25 => 21 | _ => 24)
  | 34 => (match k with | 0 => 6 | 1 => 3 | 2 => 0 | 3 => 15 | 4 => 12 | 5 => 9 | 6 => 24 | 7 => 21 | 8 => 18 | 9 => 7 | 10 => 4 | 11 => 1 | 12 => 16 | 13 => 13 | 14 => 10 | 15 => 25 | 16 => 22 | 17 => 19 | 18 => 8 | 19 => 5 | 20 => 2 | 21 => 17 | 22 => 14 | 23 => 11 | 24 => 26 | 25 => 23 | _ => 20)
  | 35 => (match k with | 0 => 8 | 1 => 5 | 2 => 2 | 3 => 17 | 4 => 14 | 5 => 11 | 6 => 26 | 7 => 23 | 8 => 20 | 9 => 7 | 10 => 4 | 11 => 1 | 12 => 16 | 13 => 13 | 14 => 10 | 15 => 25 | 16 => 22 | 17 => 19 | 18 => 6 | 19 => 3 | 20 => 0 | 21 => 15 | 22 => 12 | 23 => 9 | 24 => 24 | 25 => 21 | _ => 18)
  | 36 => (match k with | 0 => 18 | 1 => 21 | 2 => 24 | 3 => 9 | 4 => 12 | 5 => 15 | 6 => 0 | 7 => 3 | 8 => 6 | 9 => 19 | 10 => 22 | 11 => 25 | 12 => 10 | 13 => 13 | 14 => 16 | 15 => 1 | 16 => 4 | 17 => 7 | 18 => 20 | 19 => 23 | 20 => 26 | 21 => 11 | 22 => 14 | 23 => 17 | 24 => 2 | 25 => 5 | _ => 8)
  | 37 => (match k with | 0 => 20 | 1 => 23 | 2 => 26 | 3 => 11 | 4 => 14 | 5 => 17 | 6 => 2 | 7 => 5 | 8 => 8 | 9 => 19 | 10 => 22 | 11 => 25 | 12 => 10 | 13 => 13 | 14 => 16 | 15 => 1 | 16 => 4 | 17 => 7 | 18 => 18 | 19 => 21 | 20 => 24 | 21 => 9 | 22 => 12 | 23 => 15 | 24 => 0 | 25 => 3 | _ => 6)
  | 38 => (match k with | 0 => 24 | 1 => 21 | 2 => 18 | 3 => 15 | 4 => 12 | 5 => 9 | 6 => 6 | 7 => 3 | 8 => 0 | 9 => 25 | 10 => 22 | 11 => 19 | 12 => 16 | 13 => 13 | 14 => 10 | 15 => 7 | 16 => 4 | 17 => 1 | 18 => 26 | 19 => 23 | 20 => 20 | 21 => 17 | 22 => 14 | 23 => 11 | 24 => 8 | 25 => 5 | _ => 2)
  | 39 => (match k with | 0 => 26 | 1 => 23 | 2 => 20 | 3 => 17 | 4 => 14 | 5 => 11 | 6 => 8 | 7 => 5 | 8 => 2 | 9 => 25 | 10 => 22 | 11 => 19 | 12 => 16 | 13 => 13 | 14 => 10 | 15 => 7 | 16 => 4 | 17 => 1 | 18 => 24 | 19 => 21 | 20 => 18 | 21 => 15 | 22 => 12 | 23 => 9 | 24 => 6 | 25 => 3 | _ => 0)
  | 40 => (match k with | 0 => 0 | 1 => 9 | 2 => 18 | 3 => 3 | 4 => 12 | 5 => 21 | 6 => 6 | 7 => 15 | 8 => 24 | 9 => 1 | 10 => 10 | 11 => 19 | 12 => 4 | 13 => 13 | 14 => 22 | 15 => 7 | 16 => 16 | 17 => 25 | 18 => 2 | 19 => 11 | 20 => 20 | 21 => 5 | 22 => 14 | 23 => 23 | 24 => 8 | 25 => 17 | _ => 26)
  | 41 => (match k with | 0 => 2 | 1 => 11 | 2 => 20 | 3 => 5 | 4 => 14 | 5 => 23 | 6 => 8 | 7 => 17 | 8 => 26 | 9 => 1 | 10 => 10 | 11 => 19 | 12 => 4 | 13 => 13 | 14 => 22 | 15 => 7 | 16 => 16 | 17 => 25 | 18 => 0 | 19 => 9 | 20 => 18 | 21 => 3 | 22 => 12 | 23 => 21 | 24 => 6 | 25 => 15 | _ => 24)
  | 42 => (match k with | 0 => 6 | 1 => 15 | 2 => 24 | 3 => 3 | 4 => 12 | 5 => 21 | 6 => 0 | 7 => 9 | 8 => 18 | 9 => 7 | 10 => 16 | 11 => 25 | 12 => 4 | 13 => 13 | 14 => 22 | 15 => 1 | 16 => 10 | 17 => 19 | 18 => 8 | 19 => 17 | 20 => 26 | 21 => 5 | 22 => 14 | 23 => 23 | 24 => 2 | 25 => 11 | _ => 20)
  | 43 => (match k with | 0 => 8 | 1 => 17 | 2 => 26 | 3 => 5 | 4 => 14 | 5 => 23 | 6 => 2 | 7 => 11 | 8 => 20 | 9 => 7 | 10 => 16 | 11 => 25 | 12 => 4 | 13 => 13 | 14 => 22 | 15 => 1 | 16 => 10 | 17 => 19 | 18 => 6 | 19 => 15 | 20 => 24 | 21 => 3 | 22 => 12 | 23 => 21 | 24 => 0 | 25 => 9 | _ => 18)
  | 44 => (match k with | 0 => 18 | 1 => 9 | 2 => 0 | 3 => 21 | 4 => 12 | 5 => 3 | 6 => 24 | 7 => 15 | 8 => 6 | 9 => 19 | 10 => 10 | 11 => 1 | 12 => 22 | 13 => 13 | 14 => 4 | 15 => 25 | 16 => 16 | 17 => 7 | 18 => 20 | 19 => 11 | 20 => 2 | 21 => 23 | 22 => 14 | 23 => 5 | 24 => 26 | 25 => 17 | _ => 8)
  | 45 => (match k with | 0 => 20 | 1 => 11 | 2 => 2 | 3 => 23 | 4 => 14 | 5 => 5 | 6 => 26 | 7 => 17 | 8 => 8 | 9 => 19 | 10 => 10 | 11 => 1 | 12 => 22 | 13 => 13 | 14 => 4 | 15 => 25 | 16 => 16 | 17 => 7 | 18 => 18 | 19 => 9 | 20 => 0 | 21 => 21 | 22 => 12 | 23 => 3 | 24 => 24 | 25 => 15 | _ => 6)
  | 46 => (match k with | 0 => 24 | 1 => 15 | 2 => 6 | 3 => 21 | 4 => 12 | 5 => 3 | 6 => 18 | 7 => 9 | 8 => 0 | 9 => 25 | 10 => 16 | 11 => 7 | 12 => 22 | 13 => 13 | 14 => 4 | 15 => 19 | 16 => 10 | 17 => 1 | 18 => 26 | 19 => 17 | 20 => 8 | 21 => 23 | 22 => 14 | 23 => 5 | 24 => 20 | 25 => 11 | _ => 2)
  | _ => (match k with | 0 => 26 | 1 => 17 | 2 => 8 | 3 => 23 | 4 => 14 | 5 => 5 | 6 => 20 | 7 => 11 | 8 => 2 | 9 => 25 | 10 => 16 | 11 => 7 | 12 => 22 | 13 => 13 | 14 => 4 | 15 => 19 | 16 => 10 | 17 => 1 | 18 => 24 | 19 => 15 | 20 => 6 | 21 => 21 | 22 => 12 | 23 => 3 | 24 => 18 | 25 => 9 | _ => 0)
def ohInvM (g : Nat) : Nat := (match Nat.ble g 23 with | true => (match Nat.ble g 11 with | true => (match Nat.ble g 5 with | true => (match Nat.ble g 2 with | true => (match Nat.ble g 1 with | true => (match Nat.ble g 0 with | true => 0 | false => 1) | false => 2) | false => (match Nat.ble g 4 with | true => (match Nat.ble g 3 with | true => 3 | false => 4) | false => 5)) | false => (match Nat.ble g 8 with | true => (match Nat.ble g 7 with | true => (match Nat.ble g 6 with | true => 6 | false => 7) | false => 8) | false => (match Nat.ble g 10 with | true => (match Nat.ble g 9 with | true => 9 | false => 12) | false => 13))) | false => (match Nat.ble g 17 with | true => (match Nat.ble g 14 with | true => (match Nat.ble g 13 with | true => (match Nat.ble g 12 with | true => 10 | false => 11) | false => 14) | false => (match Nat.ble g 16 with | true => (match Nat.ble g 15 with | true => 15 | false => 16) | false => 18)) | false => (match Nat.ble g 20 with | true => (match Nat.ble g 19 with | true => (match Nat.ble g 18 with | true => 17 | false => 19) | false => 20) | false => (match Nat.ble g 22 with | true => (match Nat.ble g 21 with | true => 22 | false => 21) | false => 23)))) | false => (match Nat.ble g 35 with | true => (match Nat.ble g 29 with | true => (match Nat.ble g 26 with | true => (match Nat.ble g 25 with | true => (match Nat.ble g 24 with | true => 32 | false => 34) | false => 36) | false => (match Nat.ble g 28 with | true => (match Nat.ble g 27 with | true => 38 | false => 33) | false => 35)) | false => (match Nat.ble g 32 with | true => (match Nat.ble g 31 with | true => (match Nat.ble g 30 with | true => 37 | false => 39) | false => 24) | false => (match Nat.ble g 34 with | true => (match Nat.ble g 33 with | true => 28 | false => 25) | false => 29))) | false => (match Nat.ble g 41 with | true => (match Nat.ble g 38 with | true => (match Nat.ble g 37 with | true => (match Nat.ble g 36 with | true => 26 | false => 30) | false => 27) | false => (match Nat.ble g 40 with | true => (match Nat.ble g 39 with | true => 31 | false => 40) | false => 44)) | false => (match Nat.ble g 44 with | true => (match Nat.ble g 43 with | true => (match Nat.ble g 42 with | true => 42 | false => 46) | false => 41) | false => (match Nat.ble g 46 with | true => (match Nat.ble g 45 with | true => 45 | false => 43) | false => 47)))))
def chiM (g : Nat) : Int := (match Nat.ble g 23 with | true => (match Nat.ble g 11 with | true => (match Nat.ble g 5 with | true => (match Nat.ble g 2 with | true => (match Nat.ble g 1 with | true => (match Nat.ble g 0 with | true => 1 | false => (-1 : Int)) | false => (-1 : Int)) | false => (match Nat.ble g 4 with | true => (match Nat.ble g 3 with | true => 1 | false => (-1 : Int)) | false => 1)) | false => (match Nat.ble g 8 with | true => (match Nat.ble g 7 with | true => (match Nat.ble g 6 with | true => 1 | false => (-1 : Int)) | false => 1) | false => (match Nat.ble g 10 with | true => (match Nat.ble g 9 with | true => (-1 : Int) | false => (-1 : Int)) | false => 1))) | false => (match Nat.ble g 17 with | true => (match Nat.ble g 14 with | true => (match Nat.ble g 13 with | true => (match Nat.ble g 12 with | true => (-1 : Int) | false => 1) | false => 1) | false => (match Nat.ble g 16 with | true => (match Nat.ble g 15 with | true => (-1 : Int) | false => 1) | false => (-1 : Int))) | false => (match Nat.ble g 20 with | true => (match Nat.ble g 19 with | true => (match Nat.ble g 18 with | true => (-1 : Int) | false => 1) | false => (-1 : Int)) | false => (match Nat.ble g 22 with | true => (match Nat.ble g 21 with | true => 1 | false => 1) | false => (-1 : Int))))) | false => (match Nat.ble g 35 with | true => (match Nat.ble g 29 with | true => (match Nat.ble g 26 with | true => (match Nat.ble g 25 with | true => (match Nat.ble g 24 with | true => 1 | false => (-1 : Int)) | false => (-1 : Int)) | false => (match Nat.ble g 28 with | true => (match Nat.ble g 27 with | true => 1 | false => (-1 : Int)) | false => 1)) | false => (match Nat.ble g 32 with | true => (match Nat.ble g 31 with | true => (match Nat.ble g 30 with | true => 1 | false => (-1 : Int)) | false => 1) | false => (match Nat.ble g 34 with | true => (match Nat.ble g 33 with | true => (-1 : Int) | false => (-1 : Int)) | false => 1))) | false => (match Nat.ble g 41 with | true => (match Nat.ble g 38 with | true => (match Nat.ble g 37 with | true => (match Nat.ble g 36 with | true => (-1 : Int) | false => 1) | false => 1) | false => (match Nat.ble g 40 with | true => (match Nat.ble g 39 with | true => (-1 : Int) | false => 1) | false => (-1 : Int))) | false => (match Nat.ble g 44 with | true => (match Nat.ble g 43 with | true => (match Nat.ble g 42 with | true => (-1 : Int) | false => 1) | false => (-1 : Int)) | false => (match Nat.ble g 46 with | true => (match Nat.ble g 45 with | true => 1 | false => 1) | false => (-1 : Int))))))
def ohS0PosM (g i : Nat) : Nat := (match Nat.ble g 23 with | true => (match Nat.ble g 11 with | true => (match Nat.ble g 5 with | true => (match Nat.ble g 2 with | true => (match Nat.ble g 1 with | true => (match Nat.ble g 0 with | true => (match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 6) | false => (match i with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 5 | _ => 6)) | false => (match i with | 0 => 0 | 1 => 5 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 1 | _ => 6)) | false => (match Nat.ble g 4 with | true => (match Nat.ble g 3 with | true => (match i with | 0 => 0 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 6) | false => (match i with | 0 => 6 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 0)) | false => (match i with | 0 => 6 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 5 | _ => 0))) | false => (match Nat.ble g 8 with | true => (match Nat.ble g 7 with | true => (match Nat.ble g 6 with | true => (match i with | 0 => 6 | 1 => 5 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 1 | _ => 0) | false => (match i with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 0)) | false => (match i with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | _ => 5)) | false => (match Nat.ble g 10 with | true => (match Nat.ble g 9 with | true => (match i with | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 6 | _ => 5) | false => (match i with | 0 => 5 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | _ => 1)) | false => (match i with | 0 => 5 | 1 => 0 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 6 | _ => 1)))) | false => (match Nat.ble g 17 with | true => (match Nat.ble g 14 with | true => (match Nat.ble g 13 with | true => (match Nat.ble g 12 with | true => (match i with | 0 => 1 | 1 => 6 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 0 | _ => 5) | false => (match i with | 0 => 1 | 1 => 6 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 0 | _ => 5)) | false => (match i with | 0 => 5 | 1 => 6 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 0 | _ => 1)) | false => (match Nat.ble g 16 with | true => (match Nat.ble g 15 with | true => (match i with | 0 => 5 | 1 => 6 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 0 | _ => 1) | false => (match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 4 | _ => 6)) | false => (match i with | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 2 | _ => 6))) | false => (match Nat.ble g 20 with | true => (match Nat.ble g 19 with | true => (match Nat.ble g 18 with | true => (match i with | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 4 | _ => 6) | false => (match i with | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 2 | _ => 6)) | false => (match i with | 0 => 6 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 4 | _ => 0)) | false => (match Nat.ble g 22 with | true => (match Nat.ble g 21 with | true => (match i with | 0 => 6 | 1 => 4 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 2 | _ => 0) | false => (match i with | 0 => 6 | 1 => 2 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 4 | _ => 0)) | false => (match i with | 0 => 6 | 1 => 4 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 2 | _ => 0))))) | false => (match Nat.ble g 35 with | true => (match Nat.ble g 29 with | true => (match Nat.ble g 26 with | true => (match Nat.ble g 25 with | true => (match Nat.ble g 24 with | true => (match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 4 | _ => 5) | false => (match i with | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 2 | _ => 5)) | false => (match i with | 0 => 5 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 4 | _ => 1)) | false => (match Nat.ble g 28 with | true => (match Nat.ble g 27 with | true => (match i with | 0 => 5 | 1 => 4 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 2 | _ => 1) | false => (match i with | 0 => 1 | 1 => 2 | 2 => 6 | 3 => 3 | 4 => 0 | 5 => 4 | _ => 5)) | false => (match i with | 0 => 1 | 1 => 4 | 2 => 6 | 3 => 3 | 4 => 0 | 5 => 2 | _ => 5))) | false => (match Nat.ble g 32 with | true => (match Nat.ble g 31 with | true => (match Nat.ble g 30 with | true => (match i with | 0 => 5 | 1 => 2 | 2 => 6 | 3 => 3 | 4 => 0 | 5 => 4 | _ => 1) | false => (match i with | 0 => 5 | 1 => 4 | 2 => 6 | 3 => 3 | 4 => 0 | 5 => 2 | _ => 1)) | false => (match i with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 6 | _ => 4)) | false => (match Nat.ble g 34 with | true => (match Nat.ble g 33 with | true => (match i with | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 6 | _ => 2) | false => (match i with | 0 => 2 | 1 => 0 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 6 | _ => 4)) | false => (match i with | 0 => 4 | 1 => 0 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 6 | _ => 2)))) | false => (match Nat.ble g 41 with | true => (match Nat.ble g 38 with | true => (match Nat.ble g 37 with | true => (match Nat.ble g 36 with | true => (match i with | 0 => 2 | 1 => 6 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 0 | _ => 4) | false => (match i with | 0 => 4 | 1 => 6 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 0 | _ => 2)) | false => (match i with | 0 => 2 | 1 => 6 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 0 | _ => 4)) | false => (match Nat.ble g 40 with | true => (match Nat.ble g 39 with | true => (match i with | 0 => 4 | 1 => 6 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 0 | _ => 2) | false => (match i with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 5 | _ => 4)) | false => (match i with | 0 => 4 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 5 | _ => 2))) | false => (match Nat.ble g 44 with | true => (match Nat.ble g 43 with | true => (match Nat.ble g 42 with | true => (match i with | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 1 | _ => 4) | false => (match i with | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 1 | _ => 2)) | false => (match i with | 0 => 2 | 1 => 1 | 2 => 6 | 3 => 3 | 4 => 0 | 5 => 5 | _ => 4)) | false => (match Nat.ble g 46 with | true => (match Nat.ble g 45 with | true => (match i with | 0 => 4 | 1 => 1 | 2 => 6 | 3 => 3 | 4 => 0 | 5 => 5 | _ => 2) | false => (match i with | 0 => 2 | 1 => 5 | 2 => 6 | 3 => 3 | 4 => 0 | 5 => 1 | _ => 4)) | false => (match i with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 3 | 4 => 0 | 5 => 1 | _ => 2))))))
def ohParam (g : Nat) : (Nat × Nat × Nat) × Nat :=
  match g with
  | 0 => ((0, 1, 2), 0)
  | 1 => ((0, 1, 2), 1)
  | 2 => ((0, 1, 2), 2)
  | 3 => ((0, 1, 2), 3)
  | 4 => ((0, 1, 2), 4)
  | 5 => ((0, 1, 2), 5)
  | 6 => ((0, 1, 2), 6)
  | 7 => ((0, 1, 2), 7)
  | 8 => ((0, 2, 1), 0)
  | 9 => ((0, 2, 1), 1)
  | 10 => ((0, 2, 1), 2)
  | 11 => ((0, 2, 1), 3)
  | 12 => ((0, 2, 1), 4)
  | 13 => ((0, 2, 1), 5)
  | 14 => ((0, 2, 1), 6)
  | 15 => ((0, 2, 1), 7)
  | 16 => ((1, 0, 2), 0)
  | 17 => ((1, 0, 2), 1)
  | 18 => ((1, 0, 2), 2)
  | 19 => ((1, 0, 2), 3)
  | 20 => ((1, 0, 2), 4)
  | 21 => ((1, 0, 2), 5)
  | 22 => ((1, 0, 2), 6)
  | 23 => ((1, 0, 2), 7)
  | 24 => ((1, 2, 0), 0)
  | 25 => ((1, 2, 0), 1)
  | 26 => ((1, 2, 0), 2)
  | 27 => ((1, 2, 0), 3)
  | 28 => ((1, 2, 0), 4)
  | 29 => ((1, 2, 0), 5)
  | 30 => ((1, 2, 0), 6)
  | 31 => ((1, 2, 0), 7)
  | 32 => ((2, 0, 1), 0)
  | 33 => ((2, 0, 1), 1)
  | 34 => ((2, 0, 1), 2)
  | 35 => ((2, 0, 1), 3)
  | 36 => ((2, 0, 1), 4)
  | 37 => ((2, 0, 1), 5)
  | 38 => ((2, 0, 1), 6)
  | 39 => ((2, 0, 1), 7)
  | 40 => ((2, 1, 0), 0)
  | 41 => ((2, 1, 0), 1)
  | 42 => ((2, 1, 0), 2)
  | 43 => ((2, 1, 0), 3)
  | 44 => ((2, 1, 0), 4)
  | 45 => ((2, 1, 0), 5)
  | 46 => ((2, 1, 0), 6)
  | _ => ((2, 1, 0), 7)
def r0GetM (i : Nat) : Nat := match i with | 0 => 13 | _ => 22
def s1GetM (i : Nat) : Nat × Nat := (match i with | 0 => (13, 1) | 1 => (13, 0) | 2 => (22, 1) | 3 => (22, 9) | 4 => (22, 19) | 5 => (22, 0) | _ => (22, 18))
def r1GetM (i : Nat) : Nat × Nat × Nat × Int := (match i with | 0 => (13, 22, 1, 255) | 1 => (13, 22, 9, 338) | 2 => (13, 22, 19, 510) | 3 => (13, 22, 0, 148) | 4 => (13, 22, 18, 233) | 5 => (4, 22, 1, 762) | 6 => (4, 22, 9, 681) | 7 => (16, 22, 1, 289) | 8 => (16, 22, 3, 376) | 9 => (16, 22, 7, 551) | 10 => (16, 22, 15, 728) | 11 => (10, 22, 19, 1000) | 12 => (4, 22, 0, 394) | 13 => (16, 22, 0, 185) | 14 => (16, 22, 6, 283) | _ => (12, 22, 18, 447))
def t2GetM (i : Nat) : Nat × Nat × Nat × Int := (match Nat.ble i 21 with | true => (match Nat.ble i 10 with | true => (match Nat.ble i 5 with | true => (match Nat.ble i 2 with | true => (match Nat.ble i 1 with | true => (match Nat.ble i 0 with | true => (13, 11, 15, 0) | false => (13, 5, 9, 0)) | false => (13, 3, 5, 0)) | false => (match Nat.ble i 4 with | true => (match Nat.ble i 3 with | true => (13, 1, 3, 0) | false => (13, 8, 9, (-4 : Int))) | false => (13, 2, 3, (-5 : Int)))) | false => (match Nat.ble i 8 with | true => (match Nat.ble i 7 with | true => (match Nat.ble i 6 with | true => (13, 0, 1, (-4 : Int)) | false => (13, 8, 18, 0)) | false => (13, 2, 6, 0)) | false => (match Nat.ble i 9 with | true => (13, 0, 2, 0) | false => (22, 7, 19, 97)))) | false => (match Nat.ble i 16 with | true => (match Nat.ble i 13 with | true => (match Nat.ble i 12 with | true => (match Nat.ble i 11 with | true => (22, 11, 15, 0) | false => (22, 5, 9, (-15 : Int))) | false => (22, 3, 19, (-71 : Int))) | false => (match Nat.ble i 15 with | true => (match Nat.ble i 14 with | true => (22, 15, 19, 72) | false => (22, 3, 5, 0)) | false => (22, 1, 19, (-56 : Int)))) | false => (match Nat.ble i 19 with | true => (match Nat.ble i 18 with | true => (match Nat.ble i 17 with | true => (22, 9, 11, 0) | false => (4, 3, 5, 0)) | false => (22, 1, 3, 0)) | false => (match Nat.ble i 20 with | true => (22, 1, 9, 10) | false => (22, 9, 19, 42))))) | false => (match Nat.ble i 32 with | true => (match Nat.ble i 27 with | true => (match Nat.ble i 24 with | true => (match Nat.ble i 23 with | true => (match Nat.ble i 22 with | true => (22, 19, 21, 0) | false => (22, 5, 18, 41)) | false => (22, 8, 9, (-4 : Int))) | false => (match Nat.ble i 26 with | true => (match Nat.ble i 25 with | true => (22, 17, 18, (-30 : Int)) | false => (22, 6, 19, 57)) | false => (22, 2, 3, 7))) | false => (match Nat.ble i 30 with | true => (match Nat.ble i 29 with | true => (match Nat.ble i 28 with | true => (22, 1, 18, (-28 : Int)) | false => (22, 2, 9, 1)) | false => (22, 11, 18, (-22 : Int))) | false => (match Nat.ble i 31 with | true => (22, 0, 19, (-35 : Int)) | false => (22, 20, 21, (-25 : Int))))) | false => (match Nat.ble i 38 with | true => (match Nat.ble i 35 with | true => (match Nat.ble i 34 with | true => (match Nat.ble i 33 with | true => (22, 0, 1, 6) | false => (22, 0, 9, 0)) | false => (22, 9, 18, 16)) | false => (match Nat.ble i 37 with | true => (match Nat.ble i 36 with | true => (22, 18, 19, (-15 : Int)) | false => (22, 8, 18, 28)) | false => (22, 2, 6, 0))) | false => (match Nat.ble i 41 with | true => (match Nat.ble i 40 with | true => (match Nat.ble i 39 with | true => (22, 2, 18, (-18 : Int)) | false => (4, 2, 6, 0)) | false => (22, 0, 2, 0)) | false => (match Nat.ble i 42 with | true => (22, 0, 18, (-13 : Int)) | false => (22, 18, 20, 0))))))
def s2GetM (i : Nat) : Nat × Nat × Nat × Nat := (match Nat.ble i 56 with | true => (match Nat.ble i 28 with | true => (match Nat.ble i 14 with | true => (match Nat.ble i 7 with | true => (match Nat.ble i 3 with | true => (match Nat.ble i 1 with | true => (match Nat.ble i 0 with | true => (13, 22, 7, 19) | false => (13, 22, 11, 15)) | false => (match Nat.ble i 2 with | true => (13, 22, 5, 9) | false => (13, 22, 3, 19))) | false => (match Nat.ble i 5 with | true => (match Nat.ble i 4 with | true => (13, 22, 15, 19) | false => (13, 22, 3, 5)) | false => (match Nat.ble i 6 with | true => (13, 22, 1, 19) | false => (13, 22, 9, 11)))) | false => (match Nat.ble i 11 with | true => (match Nat.ble i 9 with | true => (match Nat.ble i 8 with | true => (4, 13, 3, 5) | false => (13, 22, 1, 3)) | false => (match Nat.ble i 10 with | true => (13, 22, 1, 9) | false => (13, 22, 9, 19))) | false => (match Nat.ble i 13 with | true => (match Nat.ble i 12 with | true => (13, 22, 19, 21) | false => (13, 22, 5, 18)) | false => (13, 22, 8, 9)))) | false => (match Nat.ble i 21 with | true => (match Nat.ble i 18 with | true => (match Nat.ble i 16 with | true => (match Nat.ble i 15 with | true => (13, 22, 17, 18) | false => (13, 22, 6, 19)) | false => (match Nat.ble i 17 with | true => (13, 22, 2, 3) | false => (13, 22, 1, 18))) | false => (match Nat.ble i 20 with | true => (match Nat.ble i 19 with | true => (13, 22, 2, 9) | false => (13, 22, 11, 18)) | false => (13, 22, 0, 19))) | false => (match Nat.ble i 25 with | true => (match Nat.ble i 23 with | true => (match Nat.ble i 22 with | true => (13, 22, 20, 21) | false => (13, 22, 0, 1)) | false => (match Nat.ble i 24 with | true => (13, 22, 0, 9) | false => (13, 22, 9, 18))) | false => (match Nat.ble i 27 with | true => (match Nat.ble i 26 with | true => (13, 22, 18, 19) | false => (13, 22, 8, 18)) | false => (13, 22, 2, 6))))) | false => (match Nat.ble i 42 with | true => (match Nat.ble i 35 with | true => (match Nat.ble i 32 with | true => (match Nat.ble i 30 with | true => (match Nat.ble i 29 with | true => (13, 22, 2, 18) | false => (4, 13, 2, 6)) | false => (match Nat.ble i 31 with | true => (13, 22, 0, 2) | false => (13, 22, 0, 18))) | false => (match Nat.ble i 34 with | true => (match Nat.ble i 33 with | true => (13, 22, 18, 20) | false => (4, 22, 7, 19)) | false => (4, 22, 11, 15))) | false => (match Nat.ble i 39 with | true => (match Nat.ble i 37 with | true => (match Nat.ble i 36 with | true => (4, 22, 5, 9) | false => (4, 22, 3, 19)) | false => (match Nat.ble i 38 with | true => (4, 22, 3, 5) | false => (4, 22, 1, 19))) | false => (match Nat.ble i 41 with | true => (match Nat.ble i 40 with | true => (4, 22, 9, 11) | false => (4, 22, 1, 3)) | false => (4, 22, 1, 9)))) | false => (match Nat.ble i 49 with | true => (match Nat.ble i 46 with | true => (match Nat.ble i 44 with | true => (match Nat.ble i 43 with | true => (10, 22, 7, 19) | false => (16, 22, 7, 19)) | false => (match Nat.ble i 45 with | true => (16, 22, 11, 15) | false => (16, 22, 5, 9))) | false => (match Nat.ble i 48 with | true => (match Nat.ble i 47 with | true => (16, 22, 1, 15) | false => (16, 22, 7, 9)) | false => (16, 22, 5, 15))) | false => (match Nat.ble i 53 with | true => (match Nat.ble i 51 with | true => (match Nat.ble i 50 with | true => (10, 22, 3, 19) | false => (16, 22, 15, 19)) | false => (match Nat.ble i 52 with | true => (12, 22, 15, 19) | false => (16, 22, 1, 7))) | false => (match Nat.ble i 55 with | true => (match Nat.ble i 54 with | true => (16, 22, 3, 5) | false => (16, 22, 9, 15)) | false => (10, 22, 1, 19)))))) | false => (match Nat.ble i 85 with | true => (match Nat.ble i 71 with | true => (match Nat.ble i 64 with | true => (match Nat.ble i 60 with | true => (match Nat.ble i 58 with | true => (match Nat.ble i 57 with | true => (10, 22, 9, 11) | false => (16, 22, 1, 3)) | false => (match Nat.ble i 59 with | true => (16, 22, 3, 7) | false => (16, 22, 3, 9))) | false => (match Nat.ble i 62 with | true => (match Nat.ble i 61 with | true => (16, 22, 3, 15) | false => (16, 22, 7, 15)) | false => (match Nat.ble i 63 with | true => (14, 22, 11, 19) | false => (10, 22, 9, 19)))) | false => (match Nat.ble i 68 with | true => (match Nat.ble i 66 with | true => (match Nat.ble i 65 with | true => (4, 22, 5, 18) | false => (4, 22, 8, 9)) | false => (match Nat.ble i 67 with | true => (4, 22, 2, 3) | false => (4, 22, 1, 18))) | false => (match Nat.ble i 70 with | true => (match Nat.ble i 69 with | true => (4, 22, 2, 9) | false => (4, 22, 0, 1)) | false => (4, 22, 0, 9)))) | false => (match Nat.ble i 78 with | true => (match Nat.ble i 75 with | true => (match Nat.ble i 73 with | true => (match Nat.ble i 72 with | true => (12, 22, 5, 18) | false => (16, 22, 8, 9)) | false => (match Nat.ble i 74 with | true => (12, 22, 7, 18) | false => (16, 22, 7, 18))) | false => (match Nat.ble i 77 with | true => (match Nat.ble i 76 with | true => (16, 22, 2, 15) | false => (16, 22, 17, 18)) | false => (10, 22, 6, 19))) | false => (match Nat.ble i 82 with | true => (match Nat.ble i 80 with | true => (match Nat.ble i 79 with | true => (16, 22, 1, 6) | false => (16, 22, 2, 3)) | false => (match Nat.ble i 81 with | true => (16, 22, 5, 6) | false => (16, 22, 0, 7))) | false => (match Nat.ble i 84 with | true => (match Nat.ble i 83 with | true => (16, 22, 6, 9) | false => (12, 22, 1, 18)) | false => (12, 22, 3, 18))))) | false => (match Nat.ble i 99 with | true => (match Nat.ble i 92 with | true => (match Nat.ble i 89 with | true => (match Nat.ble i 87 with | true => (match Nat.ble i 86 with | true => (16, 22, 0, 15) | false => (16, 22, 8, 15)) | false => (match Nat.ble i 88 with | true => (16, 22, 15, 18) | false => (10, 22, 11, 18))) | false => (match Nat.ble i 91 with | true => (match Nat.ble i 90 with | true => (10, 22, 0, 19) | false => (16, 22, 0, 1)) | false => (16, 22, 0, 3))) | false => (match Nat.ble i 96 with | true => (match Nat.ble i 94 with | true => (match Nat.ble i 93 with | true => (16, 22, 3, 6) | false => (16, 22, 6, 7)) | false => (match Nat.ble i 95 with | true => (16, 22, 6, 15) | false => (12, 22, 9, 18))) | false => (match Nat.ble i 98 with | true => (match Nat.ble i 97 with | true => (10, 22, 18, 19) | false => (4, 22, 8, 18)) | false => (4, 22, 2, 6)))) | false => (match Nat.ble i 106 with | true => (match Nat.ble i 103 with | true => (match Nat.ble i 101 with | true => (match Nat.ble i 100 with | true => (4, 22, 2, 18) | false => (4, 22, 0, 2)) | false => (match Nat.ble i 102 with | true => (4, 22, 0, 18) | false => (12, 22, 8, 18))) | false => (match Nat.ble i 105 with | true => (match Nat.ble i 104 with | true => (16, 22, 8, 18) | false => (16, 22, 2, 6)) | false => (12, 22, 2, 18))) | false => (match Nat.ble i 110 with | true => (match Nat.ble i 108 with | true => (match Nat.ble i 107 with | true => (16, 22, 6, 18) | false => (12, 22, 6, 18)) | false => (match Nat.ble i 109 with | true => (16, 22, 0, 2) | false => (16, 22, 0, 6))) | false => (match Nat.ble i 112 with | true => (match Nat.ble i 111 with | true => (16, 22, 6, 8) | false => (12, 22, 0, 18)) | false => (10, 22, 18, 20)))))))
def pGetM (i : Nat) : Nat × Nat × Nat × Nat × Int := (match Nat.ble i 43 with | true => (match Nat.ble i 21 with | true => (match Nat.ble i 10 with | true => (match Nat.ble i 5 with | true => (match Nat.ble i 2 with | true => (match Nat.ble i 1 with | true => (match Nat.ble i 0 with | true => (13, 4, 22, 1, 14) | false => (13, 4, 22, 9, 0)) | false => (13, 16, 22, 1, 0)) | false => (match Nat.ble i 4 with | true => (match Nat.ble i 3 with | true => (13, 16, 22, 3, (-3 : Int)) | false => (13, 16, 22, 7, 12)) | false => (13, 16, 22, 15, 10))) | false => (match Nat.ble i 8 with | true => (match Nat.ble i 7 with | true => (match Nat.ble i 6 with | true => (13, 10, 22, 19, 0) | false => (13, 4, 22, 0, 4)) | false => (13, 16, 22, 0, 0)) | false => (match Nat.ble i 9 with | true => (13, 16, 22, 6, 3) | false => (13, 12, 22, 18, 0)))) | false => (match Nat.ble i 16 with | true => (match Nat.ble i 13 with | true => (match Nat.ble i 12 with | true => (match Nat.ble i 11 with | true => (13, 13, 22, 1, 291) | false => (13, 13, 22, 9, (-296 : Int))) | false => (13, 13, 22, 19, (-308 : Int))) | false => (match Nat.ble i 15 with | true => (match Nat.ble i 14 with | true => (13, 13, 22, 0, 181) | false => (13, 13, 22, 18, (-176 : Int))) | false => (22, 13, 16, 1, (-2 : Int)))) | false => (match Nat.ble i 19 with | true => (match Nat.ble i 18 with | true => (match Nat.ble i 17 with | true => (22, 13, 16, 3, (-1 : Int)) | false => (22, 4, 13, 1, 3)) | false => (22, 13, 16, 7, (-3 : Int))) | false => (match Nat.ble i 20 with | true => (22, 10, 16, 1, (-7 : Int)) | false => (22, 10, 16, 3, 0))))) | false => (match Nat.ble i 32 with | true => (match Nat.ble i 27 with | true => (match Nat.ble i 24 with | true => (match Nat.ble i 23 with | true => (match Nat.ble i 22 with | true => (22, 14, 16, 1, 2) | false => (22, 4, 16, 1, 6)) | false => (22, 4, 16, 3, 5)) | false => (match Nat.ble i 26 with | true => (match Nat.ble i 25 with | true => (22, 14, 16, 5, (-5 : Int)) | false => (22, 4, 16, 7, 1)) | false => (22, 13, 16, 9, 3))) | false => (match Nat.ble i 30 with | true => (match Nat.ble i 29 with | true => (match Nat.ble i 28 with | true => (22, 4, 13, 9, 0) | false => (22, 13, 16, 15, 6)) | false => (22, 10, 16, 9, 12)) | false => (match Nat.ble i 31 with | true => (22, 14, 16, 9, 0) | false => (22, 4, 16, 9, 3)))) | false => (match Nat.ble i 38 with | true => (match Nat.ble i 35 with | true => (match Nat.ble i 34 with | true => (match Nat.ble i 33 with | true => (22, 14, 16, 11, 10) | false => (22, 4, 16, 15, (-7 : Int))) | false => (22, 12, 16, 15, 0)) | false => (match Nat.ble i 37 with | true => (match Nat.ble i 36 with | true => (22, 4, 13, 19, (-6 : Int)) | false => (22, 13, 16, 19, (-7 : Int))) | false => (22, 13, 14, 19, 1))) | false => (match Nat.ble i 41 with | true => (match Nat.ble i 40 with | true => (match Nat.ble i 39 with | true => (22, 10, 13, 19, (-21 : Int)) | false => (22, 10, 16, 19, (-31 : Int))) | false => (22, 12, 14, 19, 0)) | false => (match Nat.ble i 42 with | true => (22, 4, 16, 19, 1) | false => (22, 4, 14, 19, 6)))))) | false => (match Nat.ble i 65 with | true => (match Nat.ble i 54 with | true => (match Nat.ble i 49 with | true => (match Nat.ble i 46 with | true => (match Nat.ble i 45 with | true => (match Nat.ble i 44 with | true => (22, 14, 16, 19, 6) | false => (22, 4, 10, 19, (-27 : Int))) | false => (22, 10, 14, 19, 23)) | false => (match Nat.ble i 48 with | true => (match Nat.ble i 47 with | true => (22, 13, 16, 0, (-1 : Int)) | false => (22, 4, 13, 0, 1)) | false => (22, 13, 16, 6, 0))) | false => (match Nat.ble i 52 with | true => (match Nat.ble i 51 with | true => (match Nat.ble i 50 with | true => (22, 10, 16, 0, (-2 : Int)) | false => (22, 14, 16, 0, 0)) | false => (22, 4, 16, 0, 2)) | false => (match Nat.ble i 53 with | true => (22, 14, 16, 2, 2) | false => (22, 4, 16, 6, 1)))) | false => (match Nat.ble i 60 with | true => (match Nat.ble i 57 with | true => (match Nat.ble i 56 with | true => (match Nat.ble i 55 with | true => (22, 14, 16, 8, 0) | false => (22, 4, 13, 18, (-1 : Int))) | false => (22, 13, 16, 18, (-2 : Int))) | false => (match Nat.ble i 59 with | true => (match Nat.ble i 58 with | true => (22, 12, 13, 18, 3) | false => (22, 10, 16, 18, (-5 : Int))) | false => (22, 4, 16, 18, 0))) | false => (match Nat.ble i 63 with | true => (match Nat.ble i 62 with | true => (match Nat.ble i 61 with | true => (22, 14, 16, 18, 0) | false => (22, 4, 12, 18, 4)) | false => (22, 12, 16, 18, 5)) | false => (match Nat.ble i 64 with | true => (22, 10, 12, 18, 0) | false => (22, 13, 22, 1, 148))))) | false => (match Nat.ble i 76 with | true => (match Nat.ble i 71 with | true => (match Nat.ble i 68 with | true => (match Nat.ble i 67 with | true => (match Nat.ble i 66 with | true => (22, 4, 22, 1, (-110 : Int)) | false => (22, 16, 22, 1, 154)) | false => (22, 16, 22, 3, 143)) | false => (match Nat.ble i 70 with | true => (match Nat.ble i 69 with | true => (22, 16, 22, 7, (-127 : Int)) | false => (22, 13, 22, 9, (-263 : Int))) | false => (22, 4, 22, 9, (-276 : Int)))) | false => (match Nat.ble i 74 with | true => (match Nat.ble i 73 with | true => (match Nat.ble i 72 with | true => (22, 16, 22, 9, (-264 : Int)) | false => (22, 16, 22, 15, (-253 : Int))) | false => (22, 13, 22, 19, (-623 : Int))) | false => (match Nat.ble i 75 with | true => (22, 4, 22, 19, 659) | false => (22, 16, 22, 19, (-594 : Int))))) | false => (match Nat.ble i 81 with | true => (match Nat.ble i 79 with | true => (match Nat.ble i 78 with | true => (match Nat.ble i 77 with | true => (22, 14, 22, 19, 637) | false => (22, 10, 22, 19, (-710 : Int))) | false => (22, 13, 22, 0, 103)) | false => (match Nat.ble i 80 with | true => (22, 4, 22, 0, (-76 : Int)) | false => (22, 16, 22, 0, 109))) | false => (match Nat.ble i 84 with | true => (match Nat.ble i 83 with | true => (match Nat.ble i 82 with | true => (22, 16, 22, 6, (-86 : Int)) | false => (22, 13, 22, 18, (-276 : Int))) | false => (22, 4, 22, 18, 290)) | false => (match Nat.ble i 85 with | true => (22, 16, 22, 18, (-275 : Int)) | false => (22, 12, 22, 18, 276)))))))
def v2S1M (i : Nat) : Int := (match i with | 0 => (-163 : Int) | 1 => (-125 : Int) | 2 => 128 | 3 => (-186 : Int) | 4 => 354 | 5 => 109 | _ => 208)
def v2S2M (i : Nat) : Int := (match Nat.ble i 56 with | true => (match Nat.ble i 28 with | true => (match Nat.ble i 14 with | true => (match Nat.ble i 7 with | true => (match Nat.ble i 3 with | true => (match Nat.ble i 1 with | true => (match Nat.ble i 0 with | true => 7 | false => 0) | false => (match Nat.ble i 2 with | true => 1 | false => (-6 : Int))) | false => (match Nat.ble i 5 with | true => (match Nat.ble i 4 with | true => (-6 : Int) | false => 0) | false => (match Nat.ble i 6 with | true => (-4 : Int) | false => 0))) | false => (match Nat.ble i 11 with | true => (match Nat.ble i 9 with | true => (match Nat.ble i 8 with | true => 0 | false => 0) | false => (match Nat.ble i 10 with | true => (-1 : Int) | false => 3)) | false => (match Nat.ble i 13 with | true => (match Nat.ble i 12 with | true => 0 | false => 3) | false => 1))) | false => (match Nat.ble i 21 with | true => (match Nat.ble i 18 with | true => (match Nat.ble i 16 with | true => (match Nat.ble i 15 with | true => 2 | false => 5) | false => (match Nat.ble i 17 with | true => 0 | false => (-2 : Int))) | false => (match Nat.ble i 20 with | true => (match Nat.ble i 19 with | true => 0 | false => (-1 : Int)) | false => (-3 : Int))) | false => (match Nat.ble i 25 with | true => (match Nat.ble i 23 with | true => (match Nat.ble i 22 with | true => 3 | false => 0) | false => (match Nat.ble i 24 with | true => 0 | false => 1)) | false => (match Nat.ble i 27 with | true => (match Nat.ble i 26 with | true => 2 | false => 2) | false => 0)))) | false => (match Nat.ble i 42 with | true => (match Nat.ble i 35 with | true => (match Nat.ble i 32 with | true => (match Nat.ble i 30 with | true => (match Nat.ble i 29 with | true => (-2 : Int) | false => 0) | false => (match Nat.ble i 31 with | true => 0 | false => (-1 : Int))) | false => (match Nat.ble i 34 with | true => (match Nat.ble i 33 with | true => 0 | false => 31) | false => 0)) | false => (match Nat.ble i 39 with | true => (match Nat.ble i 37 with | true => (match Nat.ble i 36 with | true => (-9 : Int) | false => 19) | false => (match Nat.ble i 38 with | true => 0 | false => 14)) | false => (match Nat.ble i 41 with | true => (match Nat.ble i 40 with | true => 0 | false => 0) | false => (-5 : Int)))) | false => (match Nat.ble i 49 with | true => (match Nat.ble i 46 with | true => (match Nat.ble i 44 with | true => (match Nat.ble i 43 with | true => 0 | false => 15) | false => (match Nat.ble i 45 with | true => 8 | false => 2)) | false => (match Nat.ble i 48 with | true => (match Nat.ble i 47 with | true => 4 | false => 6) | false => (-3 : Int))) | false => (match Nat.ble i 53 with | true => (match Nat.ble i 51 with | true => (match Nat.ble i 50 with | true => (-2 : Int) | false => 14) | false => (match Nat.ble i 52 with | true => 22 | false => 3)) | false => (match Nat.ble i 55 with | true => (match Nat.ble i 54 with | true => 0 | false => (-5 : Int)) | false => (-8 : Int)))))) | false => (match Nat.ble i 85 with | true => (match Nat.ble i 71 with | true => (match Nat.ble i 64 with | true => (match Nat.ble i 60 with | true => (match Nat.ble i 58 with | true => (match Nat.ble i 57 with | true => 0 | false => (-1 : Int)) | false => (match Nat.ble i 59 with | true => 2 | false => (-1 : Int))) | false => (match Nat.ble i 62 with | true => (match Nat.ble i 61 with | true => 2 | false => 1) | false => (match Nat.ble i 63 with | true => 10 | false => 7))) | false => (match Nat.ble i 68 with | true => (match Nat.ble i 66 with | true => (match Nat.ble i 65 with | true => 14 | false => (-4 : Int)) | false => (match Nat.ble i 67 with | true => 3 | false => 8)) | false => (match Nat.ble i 70 with | true => (match Nat.ble i 69 with | true => (-2 : Int) | false => 2) | false => (-2 : Int)))) | false => (match Nat.ble i 78 with | true => (match Nat.ble i 75 with | true => (match Nat.ble i 73 with | true => (match Nat.ble i 72 with | true => 0 | false => 3) | false => (match Nat.ble i 74 with | true => (-2 : Int) | false => 8)) | false => (match Nat.ble i 77 with | true => (match Nat.ble i 76 with | true => 4 | false => 10) | false => 0)) | false => (match Nat.ble i 82 with | true => (match Nat.ble i 80 with | true => (match Nat.ble i 79 with | true => 1 | false => (-1 : Int)) | false => (match Nat.ble i 81 with | true => (-1 : Int) | false => 3)) | false => (match Nat.ble i 84 with | true => (match Nat.ble i 83 with | true => 2 | false => 1) | false => 6)))) | false => (match Nat.ble i 99 with | true => (match Nat.ble i 92 with | true => (match Nat.ble i 89 with | true => (match Nat.ble i 87 with | true => (match Nat.ble i 86 with | true => 3 | false => (-2 : Int)) | false => (match Nat.ble i 88 with | true => 6 | false => 7)) | false => (match Nat.ble i 91 with | true => (match Nat.ble i 90 with | true => (-3 : Int) | false => 0) | false => (-1 : Int))) | false => (match Nat.ble i 96 with | true => (match Nat.ble i 94 with | true => (match Nat.ble i 93 with | true => 0 | false => (-2 : Int)) | false => (match Nat.ble i 95 with | true => (-1 : Int) | false => (-4 : Int))) | false => (match Nat.ble i 98 with | true => (match Nat.ble i 97 with | true => 0 | false => 8) | false => 0))) | false => (match Nat.ble i 106 with | true => (match Nat.ble i 103 with | true => (match Nat.ble i 101 with | true => (match Nat.ble i 100 with | true => 5 | false => 0) | false => (match Nat.ble i 102 with | true => 3 | false => 0)) | false => (match Nat.ble i 105 with | true => (match Nat.ble i 104 with | true => 5 | false => 1) | false => 0)) | false => (match Nat.ble i 110 with | true => (match Nat.ble i 108 with | true => (match Nat.ble i 107 with | true => 3 | false => (-3 : Int)) | false => (match Nat.ble i 109 with | true => 0 | false => 1)) | false => (match Nat.ble i 112 with | true => (match Nat.ble i 111 with | true => 0 | false => 2) | false => 0))))))
def v2S0M : Int := 4347
def s1N1M (i j : Nat) : Int := (match i with | 0 => (match j with | 0 => 617 | 1 => 617 | 2 => 257 | 3 => (-11790 : Int) | 4 => 257 | 5 => 146 | _ => 146) | 1 => (match j with | 0 => 275 | 1 => 275 | 2 => 275 | 3 => (-11071 : Int) | 4 => 104 | 5 => 104 | _ => 104) | 2 => (match j with | 0 => (-615 : Int) | 1 => (-543 : Int) | 2 => (-236 : Int) | 3 => (-259 : Int) | 4 => (-236 : Int) | 5 => (-135 : Int) | _ => 10825) | 3 => (match j with | 0 => 268 | 1 => 625 | 2 => 625 | 3 => 282 | 4 => 134 | 5 => 134 | _ => (-11573 : Int)) | 4 => (match j with | 0 => (-130 : Int) | 1 => (-835 : Int) | 2 => (-288 : Int) | 3 => (-354 : Int) | 4 => (-288 : Int) | 5 => (-146 : Int) | _ => 13860) | 5 => (match j with | 0 => (-281 : Int) | 1 => (-263 : Int) | 2 => (-263 : Int) | 3 => (-171 : Int) | 4 => (-102 : Int) | 5 => (-102 : Int) | _ => 10569) | _ => (match j with | 0 => (-83 : Int) | 1 => (-293 : Int) | 2 => (-293 : Int) | 3 => (-186 : Int) | 4 => (-89 : Int) | 5 => (-89 : Int) | _ => 11668))
def s2N2M (i j : Nat) : Int := (match Nat.ble i 56 with | true => (match Nat.ble i 28 with | true => (match Nat.ble i 14 with | true => (match Nat.ble i 7 with | true => (match Nat.ble i 3 with | true => (match Nat.ble i 1 with | true => (match Nat.ble i 0 with | true => (match j with | 0 => (-21416 : Int) | 1 => (-35416 : Int) | 2 => (-21416 : Int) | 3 => (-27961 : Int) | 4 => (-21416 : Int) | 5 => (-22416 : Int) | _ => 462584) | false => (match j with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 0)) | false => (match Nat.ble i 2 with | true => (match j with | 0 => (-7920 : Int) | 1 => (-3920 : Int) | 2 => (-2920 : Int) | 3 => (-6695 : Int) | 4 => (-7920 : Int) | 5 => (-3920 : Int) | _ => 113080) | false => (match j with | 0 => 18088 | 1 => 33088 | 2 => 22088 | 3 => 25023 | 4 => 17088 | 5 => 15088 | _ => (-465912 : Int)))) | false => (match Nat.ble i 5 with | true => (match Nat.ble i 4 with | true => (match j with | 0 => 12216 | 1 => 31216 | 2 => 16216 | 3 => 20136 | 4 => 16216 | 5 => 13216 | _ => (-350784 : Int)) | false => (match j with | 0 => 0 | 1 => 0 | 2 => 5000 | 3 => 0 | 4 => (-5000 : Int) | 5 => 0 | _ => 0)) | false => (match Nat.ble i 6 with | true => (match j with | 0 => 16168 | 1 => 35168 | 2 => 16168 | 3 => 23328 | 4 => 16168 | 5 => 12168 | _ => (-467832 : Int)) | false => (match j with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 0)))) | false => (match Nat.ble i 11 with | true => (match Nat.ble i 9 with | true => (match Nat.ble i 8 with | true => (match j with | 0 => 0 | 1 => 0 | 2 => (-18000 : Int) | 3 => 0 | 4 => 18000 | 5 => 0 | _ => 0) | false => (match j with | 0 => 0 | 1 => (-4000 : Int) | 2 => 4000 | 3 => 0 | 4 => (-1000 : Int) | 5 => 1000 | _ => 0)) | false => (match Nat.ble i 10 with | true => (match j with | 0 => 7280 | 1 => 7280 | 2 => 3280 | 3 => 6130 | 4 => 3280 | 5 => 2280 | _ => (-113720 : Int)) | false => (match j with | 0 => (-8376 : Int) | 1 => (-27376 : Int) | 2 => (-12376 : Int) | 3 => (-16746 : Int) | 4 => (-12376 : Int) | 5 => (-9376 : Int) | _ => 354624))) | false => (match Nat.ble i 13 with | true => (match Nat.ble i 12 with | true => (match j with | 0 => 0 | 1 => 15000 | 2 => (-15000 : Int) | 3 => 0 | 4 => 3000 | 5 => (-3000 : Int) | _ => 0) | false => (match j with | 0 => (-11736 : Int) | 1 => (-10736 : Int) | 2 => (-9736 : Int) | 3 => 110819 | 4 => (-11736 : Int) | 5 => (-7736 : Int) | _ => 123264)) | false => (match j with | 0 => (-2024 : Int) | 1 => (-1024 : Int) | 2 => (-1024 : Int) | 3 => (-115904 : Int) | 4 => (-2024 : Int) | 5 => (-2024 : Int) | _ => 158976)))) | false => (match Nat.ble i 21 with | true => (match Nat.ble i 18 with | true => (match Nat.ble i 16 with | true => (match Nat.ble i 15 with | true => (match j with | 0 => (-4328 : Int) | 1 => (-7328 : Int) | 2 => (-7328 : Int) | 3 => 117062 | 4 => (-4328 : Int) | 5 => (-4328 : Int) | _ => 9672) | false => (match j with | 0 => (-11808 : Int) | 1 => (-29808 : Int) | 2 => (-15808 : Int) | 3 => (-133893 : Int) | 4 => (-14808 : Int) | 5 => (-12808 : Int) | _ => 512192)) | false => (match Nat.ble i 17 with | true => (match j with | 0 => 5256 | 1 => 1256 | 2 => 6256 | 3 => (-109774 : Int) | 4 => 256 | 5 => 2256 | _ => 45256) | false => (match j with | 0 => 9944 | 1 => 12944 | 2 => 8944 | 3 => (-112401 : Int) | 4 => 5944 | 5 => 4944 | _ => (-125056 : Int)))) | false => (match Nat.ble i 20 with | true => (match Nat.ble i 19 with | true => (match j with | 0 => 1768 | 1 => 1768 | 2 => 768 | 3 => 115678 | 4 => 1768 | 5 => 768 | _ => (-159232 : Int)) | false => (match j with | 0 => 3176 | 1 => 6176 | 2 => 6176 | 3 => (-118079 : Int) | 4 => 3176 | 5 => 3176 | _ => (-10824 : Int))) | false => (match j with | 0 => 9120 | 1 => 28120 | 2 => 13120 | 3 => 131520 | 4 => 12120 | 5 => 9120 | _ => (-514880 : Int)))) | false => (match Nat.ble i 25 with | true => (match Nat.ble i 23 with | true => (match Nat.ble i 22 with | true => (match j with | 0 => (-5840 : Int) | 1 => (-6840 : Int) | 2 => (-24840 : Int) | 3 => (-135390 : Int) | 4 => (-3840 : Int) | 5 => (-9840 : Int) | _ => 343160) | false => (match j with | 0 => 5256 | 1 => 5256 | 2 => 1256 | 3 => (-109774 : Int) | 4 => 2256 | 5 => 1256 | _ => 45256)) | false => (match Nat.ble i 24 with | true => (match j with | 0 => 1512 | 1 => 1512 | 2 => 1512 | 3 => 115452 | 4 => 512 | 5 => 512 | _ => (-159488 : Int)) | false => (match j with | 0 => (-2536 : Int) | 1 => (-5536 : Int) | 2 => (-5536 : Int) | 3 => 118644 | 4 => (-2536 : Int) | 5 => (-2536 : Int) | _ => 11464))) | false => (match Nat.ble i 27 with | true => (match Nat.ble i 26 with | true => (match j with | 0 => (-4432 : Int) | 1 => (-20432 : Int) | 2 => (-5432 : Int) | 3 => (-134147 : Int) | 4 => (-8432 : Int) | 5 => (-5432 : Int) | _ => 344568) | false => (match j with | 0 => (-5584 : Int) | 1 => (-7584 : Int) | 2 => (-7584 : Int) | 3 => 1836 | 4 => (-5584 : Int) | 5 => (-5584 : Int) | _ => 169416)) | false => (match j with | 0 => 0 | 1 => 1000 | 2 => (-1000 : Int) | 3 => 0 | 4 => 1000 | 5 => (-1000 : Int) | _ => 0))))) | false => (match Nat.ble i 42 with | true => (match Nat.ble i 35 with | true => (match Nat.ble i 32 with | true => (match Nat.ble i 30 with | true => (match Nat.ble i 29 with | true => (match j with | 0 => 4304 | 1 => 7304 | 2 => 6304 | 3 => (-2966 : Int) | 4 => 4304 | 5 => 3304 | _ => (-170696 : Int)) | false => (match j with | 0 => 0 | 1 => (-3000 : Int) | 2 => 3000 | 3 => 0 | 4 => (-3000 : Int) | 5 => 3000 | _ => 0)) | false => (match Nat.ble i 31 with | true => (match j with | 0 => 0 | 1 => 0 | 2 => (-1000 : Int) | 3 => 0 | 4 => 1000 | 5 => 0 | _ => 0) | false => (match j with | 0 => 3664 | 1 => 6664 | 2 => 6664 | 3 => (-3531 : Int) | 4 => 2664 | 5 => 2664 | _ => (-171336 : Int)))) | false => (match Nat.ble i 34 with | true => (match Nat.ble i 33 with | true => (match j with | 0 => 0 | 1 => 0 | 2 => 3000 | 3 => 0 | 4 => (-3000 : Int) | 5 => 0 | _ => 0) | false => (match j with | 0 => 524168 | 1 => (-62832 : Int) | 2 => (-48832 : Int) | 3 => (-49922 : Int) | 4 => (-48832 : Int) | 5 => (-62832 : Int) | _ => 524168)) | false => (match j with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 0))) | false => (match Nat.ble i 39 with | true => (match Nat.ble i 37 with | true => (match Nat.ble i 36 with | true => (match j with | 0 => (-371864 : Int) | 1 => 23136 | 2 => 18136 | 3 => 23831 | 4 => 42136 | 5 => 23136 | _ => (-154864 : Int)) | false => (match j with | 0 => 530824 | 1 => (-61176 : Int) | 2 => (-61176 : Int) | 3 => (-44046 : Int) | 4 => (-37176 : Int) | 5 => (-37176 : Int) | _ => 530824)) | false => (match Nat.ble i 38 with | true => (match j with | 0 => 0 | 1 => 0 | 2 => 24000 | 3 => 0 | 4 => (-24000 : Int) | 5 => 0 | _ => 0) | false => (match j with | 0 => 534664 | 1 => (-76336 : Int) | 2 => (-38336 : Int) | 3 => (-40656 : Int) | 4 => (-38336 : Int) | 5 => (-28336 : Int) | _ => 534664))) | false => (match Nat.ble i 41 with | true => (match Nat.ble i 40 with | true => (match j with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 0) | false => (match j with | 0 => 0 | 1 => 19000 | 2 => (-19000 : Int) | 3 => 0 | 4 => 5000 | 5 => (-5000 : Int) | _ => 0)) | false => (match j with | 0 => (-376344 : Int) | 1 => 37656 | 2 => 18656 | 3 => 19876 | 4 => 18656 | 5 => 13656 | _ => (-159344 : Int))))) | false => (match Nat.ble i 49 with | true => (match Nat.ble i 46 with | true => (match Nat.ble i 44 with | true => (match Nat.ble i 43 with | true => (match j with | 0 => 0 | 1 => (-556000 : Int) | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 556000) | false => (match j with | 0 => (-57832 : Int) | 1 => (-57832 : Int) | 2 => (-44832 : Int) | 3 => (-45922 : Int) | 4 => (-44832 : Int) | 5 => 442168 | _ => 442168)) | false => (match Nat.ble i 45 with | true => (match j with | 0 => (-22416 : Int) | 1 => (-23416 : Int) | 2 => (-37416 : Int) | 3 => (-23961 : Int) | 4 => (-23416 : Int) | 5 => 481584 | _ => (-1416 : Int)) | false => (match j with | 0 => (-12840 : Int) | 1 => (-12840 : Int) | 2 => (-11840 : Int) | 3 => (-9390 : Int) | 4 => (-11840 : Int) | 5 => 117160 | _ => 117160))) | false => (match Nat.ble i 48 with | true => (match Nat.ble i 47 with | true => (match j with | 0 => (-15168 : Int) | 1 => (-11168 : Int) | 2 => (-30168 : Int) | 3 => (-16328 : Int) | 4 => (-12168 : Int) | 5 => 475832 | _ => (-106168 : Int)) | false => (match j with | 0 => (-41008 : Int) | 1 => (-23008 : Int) | 2 => (-27008 : Int) | 3 => (-24718 : Int) | 4 => (-23008 : Int) | 5 => 439992 | _ => 125992)) | false => (match j with | 0 => 8296 | 1 => 9296 | 2 => 28296 | 3 => 13441 | 4 => 6296 | 5 => (-365704 : Int) | _ => 117296))) | false => (match Nat.ble i 53 with | true => (match Nat.ble i 51 with | true => (match Nat.ble i 50 with | true => (match j with | 0 => 6872 | 1 => 445872 | 2 => 5872 | 3 => 2887 | 4 => 1872 | 5 => 1872 | _ => (-567128 : Int)) | false => (match j with | 0 => (-31304 : Int) | 1 => (-50304 : Int) | 2 => (-51304 : Int) | 3 => (-38159 : Int) | 4 => (-33304 : Int) | 5 => 491696 | _ => 322696)) | false => (match Nat.ble i 52 with | true => (match j with | 0 => (-30432 : Int) | 1 => (-46432 : Int) | 2 => 365568 | 3 => (-36272 : Int) | 4 => (-30432 : Int) | 5 => (-46432 : Int) | _ => 365568) | false => (match j with | 0 => (-35168 : Int) | 1 => (-12168 : Int) | 2 => (-17168 : Int) | 3 => (-18328 : Int) | 4 => (-17168 : Int) | 5 => 432832 | _ => 19832))) | false => (match Nat.ble i 55 with | true => (match Nat.ble i 54 with | true => (match j with | 0 => 0 | 1 => 0 | 2 => 4000 | 3 => 0 | 4 => (-4000 : Int) | 5 => 0 | _ => 0) | false => (match j with | 0 => 17168 | 1 => 18168 | 2 => 36168 | 3 => 19328 | 4 => 14168 | 5 => (-486832 : Int) | _ => (-3832 : Int))) | false => (match j with | 0 => 35168 | 1 => 123168 | 2 => 17168 | 3 => 18328 | 4 => 17168 | 5 => 12168 | _ => (-575832 : Int))))))) | false => (match Nat.ble i 85 with | true => (match Nat.ble i 71 with | true => (match Nat.ble i 64 with | true => (match Nat.ble i 60 with | true => (match Nat.ble i 58 with | true => (match Nat.ble i 57 with | true => (match j with | 0 => 0 | 1 => 0 | 2 => (-18000 : Int) | 3 => 0 | 4 => 18000 | 5 => 0 | _ => 0) | false => (match j with | 0 => 8280 | 1 => 3280 | 2 => 7280 | 3 => 4130 | 4 => 3280 | 5 => (-108720 : Int) | _ => (-9720 : Int))) | false => (match Nat.ble i 59 with | true => (match j with | 0 => (-26376 : Int) | 1 => (-8376 : Int) | 2 => (-9376 : Int) | 3 => (-13746 : Int) | 4 => (-13376 : Int) | 5 => 324624 | _ => 10624) | false => (match j with | 0 => 11560 | 1 => 11560 | 2 => 14560 | 3 => 8260 | 4 => 6560 | 5 => (-118440 : Int) | _ => (-118440 : Int)))) | false => (match Nat.ble i 62 with | true => (match Nat.ble i 61 with | true => (match j with | 0 => (-5096 : Int) | 1 => (-6096 : Int) | 2 => (-21096 : Int) | 3 => (-10616 : Int) | 4 => (-7096 : Int) | 5 => 368904 | _ => (-114096 : Int)) | false => (match j with | 0 => (-21280 : Int) | 1 => (-2280 : Int) | 2 => 11720 | 3 => (-3130 : Int) | 4 => (-6280 : Int) | 5 => (-44280 : Int) | _ => 124720)) | false => (match Nat.ble i 63 with | true => (match j with | 0 => (-22752 : Int) | 1 => (-56752 : Int) | 2 => (-22752 : Int) | 3 => (-29492 : Int) | 4 => 373248 | 5 => (-20752 : Int) | _ => 373248) | false => (match j with | 0 => (-13376 : Int) | 1 => (-78376 : Int) | 2 => (-28376 : Int) | 3 => (-14746 : Int) | 4 => (-10376 : Int) | 5 => (-9376 : Int) | _ => 451624)))) | false => (match Nat.ble i 68 with | true => (match Nat.ble i 66 with | true => (match Nat.ble i 65 with | true => (match j with | 0 => 570456 | 1 => (-29544 : Int) | 2 => (-24544 : Int) | 3 => (-29074 : Int) | 4 => (-45544 : Int) | 5 => (-26544 : Int) | _ => 167456) | false => (match j with | 0 => (-9648 : Int) | 1 => 6352 | 2 => 6352 | 3 => 7842 | 4 => 9352 | 5 => 9352 | _ => (-195648 : Int))) | false => (match Nat.ble i 67 with | true => (match j with | 0 => 364904 | 1 => (-11096 : Int) | 2 => (-33096 : Int) | 3 => (-13616 : Int) | 4 => (-6096 : Int) | 5 => (-14096 : Int) | _ => (-38096 : Int)) | false => (match j with | 0 => 574936 | 1 => (-44064 : Int) | 2 => (-25064 : Int) | 3 => (-25119 : Int) | 4 => (-22064 : Int) | 5 => (-17064 : Int) | _ => 171936))) | false => (match Nat.ble i 70 with | true => (match Nat.ble i 69 with | true => (match j with | 0 => (-11056 : Int) | 1 => 7944 | 2 => 4944 | 3 => 6599 | 4 => 7944 | 5 => 4944 | _ => (-197056 : Int)) | false => (match j with | 0 => 366312 | 1 => (-28688 : Int) | 2 => (-9688 : Int) | 3 => (-12373 : Int) | 4 => (-12688 : Int) | 5 => (-7688 : Int) | _ => (-36688 : Int))) | false => (match j with | 0 => (-11952 : Int) | 1 => 7048 | 2 => 7048 | 3 => 5808 | 4 => 4048 | 5 => 4048 | _ => (-197952 : Int))))) | false => (match Nat.ble i 78 with | true => (match Nat.ble i 75 with | true => (match Nat.ble i 73 with | true => (match Nat.ble i 72 with | true => (match j with | 0 => 0 | 1 => 0 | 2 => 122000 | 3 => 0 | 4 => 0 | 5 => 0 | _ => (-122000 : Int)) | false => (match j with | 0 => (-12760 : Int) | 1 => (-13760 : Int) | 2 => (-13760 : Int) | 3 => (-11085 : Int) | 4 => (-12760 : Int) | 5 => 126240 | _ => 172240)) | false => (match Nat.ble i 74 with | true => (match j with | 0 => 8408 | 1 => 3408 | 2 => 13408 | 3 => 4243 | 4 => 3408 | 5 => 7408 | _ => (-131592 : Int)) | false => (match j with | 0 => (-41544 : Int) | 1 => (-22544 : Int) | 2 => (-27544 : Int) | 3 => (-26074 : Int) | 4 => (-24544 : Int) | 5 => 495456 | _ => 135456))) | false => (match Nat.ble i 77 with | true => (match Nat.ble i 76 with | true => (match j with | 0 => (-13784 : Int) | 1 => (-11784 : Int) | 2 => (-29784 : Int) | 3 => (-15989 : Int) | 4 => (-11784 : Int) | 5 => 521216 | _ => (-150784 : Int)) | false => (match j with | 0 => (-20136 : Int) | 1 => (-20136 : Int) | 2 => (-21136 : Int) | 3 => (-22831 : Int) | 4 => (-36136 : Int) | 5 => 539864 | _ => 10864)) | false => (match j with | 0 => (-1000 : Int) | 1 => (-601000 : Int) | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1000 | _ => 601000))) | false => (match Nat.ble i 82 with | true => (match Nat.ble i 80 with | true => (match Nat.ble i 79 with | true => (match j with | 0 => (-7688 : Int) | 1 => (-3688 : Int) | 2 => (-7688 : Int) | 3 => (-5373 : Int) | 4 => (-4688 : Int) | 5 => 118312 | _ => 65312) | false => (match j with | 0 => 7024 | 1 => 4024 | 2 => 7024 | 3 => 3904 | 4 => 3024 | 5 => (-153976 : Int) | _ => 35024)) | false => (match Nat.ble i 81 with | true => (match j with | 0 => (-80 : Int) | 1 => 920 | 2 => 4920 | 3 => 1695 | 4 => (-2080 : Int) | 5 => (-9080 : Int) | _ => (-55080 : Int)) | false => (match j with | 0 => (-32376 : Int) | 1 => (-11376 : Int) | 2 => (-15376 : Int) | 3 => (-16746 : Int) | 4 => (-15376 : Int) | 5 => 479624 | _ => (-23376 : Int)))) | false => (match Nat.ble i 84 with | true => (match Nat.ble i 83 with | true => (match j with | 0 => (-10712 : Int) | 1 => (-11712 : Int) | 2 => (-14712 : Int) | 3 => (-9277 : Int) | 4 => (-7712 : Int) | 5 => 128288 | _ => 174288) | false => (match j with | 0 => (-7768 : Int) | 1 => (-6768 : Int) | 2 => (-12768 : Int) | 3 => (-3678 : Int) | 4 => (-2768 : Int) | 5 => (-2768 : Int) | _ => 132232)) | false => (match j with | 0 => (-34784 : Int) | 1 => (-16784 : Int) | 2 => 311216 | 3 => (-17989 : Int) | 4 => (-11784 : Int) | 5 => (-16784 : Int) | _ => 142216))))) | false => (match Nat.ble i 99 with | true => (match Nat.ble i 92 with | true => (match Nat.ble i 89 with | true => (match Nat.ble i 87 with | true => (match Nat.ble i 86 with | true => (match j with | 0 => (-11352 : Int) | 1 => (-9352 : Int) | 2 => (-27352 : Int) | 3 => (-13842 : Int) | 4 => (-9352 : Int) | 5 => 523648 | _ => (-148352 : Int)) | false => (match j with | 0 => 6072 | 1 => 6072 | 2 => 24072 | 3 => 9712 | 4 => 3072 | 5 => (-358928 : Int) | _ => 170072)) | false => (match Nat.ble i 88 with | true => (match j with | 0 => (-16296 : Int) | 1 => (-16296 : Int) | 2 => (-35296 : Int) | 3 => (-19441 : Int) | 4 => (-14296 : Int) | 5 => 543704 | _ => 14704) | false => (match j with | 0 => (-14016 : Int) | 1 => 354984 | 2 => (-11016 : Int) | 3 => (-15311 : Int) | 4 => (-29016 : Int) | 5 => (-10016 : Int) | _ => 16984))) | false => (match Nat.ble i 91 with | true => (match Nat.ble i 90 with | true => (match j with | 0 => 6280 | 1 => 436280 | 2 => 6280 | 3 => 4130 | 4 => 3280 | 5 => 2280 | _ => (-622720 : Int)) | false => (match j with | 0 => (-1000 : Int) | 1 => 1000 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => (-45000 : Int) | _ => 45000)) | false => (match j with | 0 => 6768 | 1 => 3768 | 2 => 6768 | 3 => 3678 | 4 => 2768 | 5 => (-154232 : Int) | _ => 34768))) | false => (match Nat.ble i 96 with | true => (match Nat.ble i 94 with | true => (match Nat.ble i 93 with | true => (match j with | 0 => 720 | 1 => (-280 : Int) | 2 => (-280 : Int) | 3 => (-1130 : Int) | 4 => (-1280 : Int) | 5 => 9720 | _ => 55720) | false => (match j with | 0 => 25688 | 1 => 6688 | 2 => 7688 | 3 => 11373 | 4 => 10688 | 5 => (-316312 : Int) | _ => 43688)) | false => (match Nat.ble i 95 with | true => (match j with | 0 => 4920 | 1 => 4920 | 2 => 19920 | 3 => 8695 | 4 => 4920 | 5 => (-360080 : Int) | _ => 168920) | false => (match j with | 0 => 11968 | 1 => 26968 | 2 => (-357032 : Int) | 3 => 13503 | 4 => 7968 | 5 => 8968 | _ => (-19032 : Int)))) | false => (match Nat.ble i 98 with | true => (match Nat.ble i 97 with | true => (match j with | 0 => 0 | 1 => (-434000 : Int) | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 434000) | false => (match j with | 0 => 206832 | 1 => (-14168 : Int) | 2 => (-14168 : Int) | 3 => (-14328 : Int) | 4 => (-14168 : Int) | 5 => (-14168 : Int) | _ => 206832)) | false => (match j with | 0 => 0 | 1 => 3000 | 2 => (-3000 : Int) | 3 => 0 | 4 => 3000 | 5 => (-3000 : Int) | _ => 0)))) | false => (match Nat.ble i 106 with | true => (match Nat.ble i 103 with | true => (match Nat.ble i 101 with | true => (match Nat.ble i 100 with | true => (match j with | 0 => 209392 | 1 => (-14608 : Int) | 2 => (-11608 : Int) | 3 => (-12068 : Int) | 4 => (-11608 : Int) | 5 => (-8608 : Int) | _ => 209392) | false => (match j with | 0 => 0 | 1 => 0 | 2 => 3000 | 3 => 0 | 4 => (-3000 : Int) | 5 => 0 | _ => 0)) | false => (match Nat.ble i 102 with | true => (match j with | 0 => 210672 | 1 => (-13328 : Int) | 2 => (-13328 : Int) | 3 => (-10938 : Int) | 4 => (-7328 : Int) | 5 => (-7328 : Int) | _ => 210672) | false => (match j with | 0 => 1000 | 1 => 0 | 2 => 167000 | 3 => 0 | 4 => (-1000 : Int) | 5 => 0 | _ => (-167000 : Int)))) | false => (match Nat.ble i 105 with | true => (match Nat.ble i 104 with | true => (match j with | 0 => (-13168 : Int) | 1 => (-13168 : Int) | 2 => (-14168 : Int) | 3 => (-12328 : Int) | 4 => (-14168 : Int) | 5 => 181832 | _ => 181832) | false => (match j with | 0 => (-6304 : Int) | 1 => (-4304 : Int) | 2 => (-7304 : Int) | 3 => (-5034 : Int) | 4 => (-4304 : Int) | 5 => 163696 | _ => 20696)) | false => (match j with | 0 => (-1000 : Int) | 1 => 0 | 2 => (-167000 : Int) | 3 => 0 | 4 => 1000 | 5 => 0 | _ => 167000))) | false => (match Nat.ble i 110 with | true => (match Nat.ble i 108 with | true => (match Nat.ble i 107 with | true => (match j with | 0 => (-10608 : Int) | 1 => (-10608 : Int) | 2 => (-14608 : Int) | 3 => (-10068 : Int) | 4 => (-8608 : Int) | 5 => 184392 | _ => 184392) | false => (match j with | 0 => 7304 | 1 => 4304 | 2 => 3304 | 3 => 5034 | 4 => 3304 | 5 => 7304 | _ => (-187696 : Int))) | false => (match Nat.ble i 109 with | true => (match j with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 0) | false => (match j with | 0 => (-5664 : Int) | 1 => (-3664 : Int) | 2 => (-6664 : Int) | 3 => (-4469 : Int) | 4 => (-3664 : Int) | 5 => 164336 | _ => 21336))) | false => (match Nat.ble i 112 with | true => (match Nat.ble i 111 with | true => (match j with | 0 => 0 | 1 => 0 | 2 => (-3000 : Int) | 3 => 0 | 4 => 3000 | 5 => 0 | _ => 0) | false => (match j with | 0 => (-6664 : Int) | 1 => (-6664 : Int) | 2 => (-2664 : Int) | 3 => (-4469 : Int) | 4 => (-2664 : Int) | 5 => (-3664 : Int) | _ => 188336)) | false => (match j with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 0)))))))
def rhoGetM (i j : Nat) : Int := (match i with | 0 => (match j with | 0 => (-63137060 : Int) | 1 => (-159331125 : Int) | 2 => (-151284696 : Int) | 3 => (-41879151 : Int) | 4 => (-151284696 : Int) | 5 => (-154657284 : Int) | _ => 641057693) | 1 => (match j with | 0 => 45530383 | 1 => 30756708 | 2 => 30756708 | 3 => (-38733487 : Int) | 4 => 102975450 | 5 => 102975450 | _ => (-280901378 : Int)) | 2 => (match j with | 0 => (-180680736 : Int) | 1 => (-448775897 : Int) | 2 => (-243734231 : Int) | 3 => (-364044133 : Int) | 4 => (-243734231 : Int) | 5 => (-167448323 : Int) | _ => 1555797957) | 3 => (match j with | 0 => (-76225839 : Int) | 1 => (-59562532 : Int) | 2 => (-59562532 : Int) | 3 => (-211892964 : Int) | 4 => (-77001236 : Int) | 5 => (-77001236 : Int) | _ => 522768433) | 4 => (match j with | 0 => (-868341 : Int) | 1 => (-16957211 : Int) | 2 => (-16957211 : Int) | 3 => 220129708 | 4 => (-31578825 : Int) | 5 => (-31578825 : Int) | _ => (-70533802 : Int)) | 5 => (match j with | 0 => (-1781918695 : Int) | 1 => 769719308 | 2 => 471816765 | 3 => 495527191 | 4 => 471816765 | 5 => 464756253 | _ => (-809509679 : Int)) | 6 => (match j with | 0 => 310038919 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => (-310038919 : Int)) | 7 => (match j with | 0 => 79465313 | 1 => (-79465313 : Int) | 2 => 0 | 3 => 0 | 4 => 0 | 5 => (-708610548 : Int) | _ => 708610548) | 8 => (match j with | 0 => (-7055723 : Int) | 1 => (-120150236 : Int) | 2 => (-171217414 : Int) | 3 => (-69905119 : Int) | 4 => (-26959983 : Int) | 5 => (-384378303 : Int) | _ => 805196240) | 9 => (match j with | 0 => 470707481 | 1 => 284341050 | 2 => 363793225 | 3 => 378858813 | 4 => 363793225 | 5 => (-1191055294 : Int) | _ => (-671778534 : Int)) | 10 => (match j with | 0 => 313889487 | 1 => 311402260 | 2 => 566483700 | 3 => 371967342 | 4 => 329981943 | 5 => (-1625335852 : Int) | _ => (-260213845 : Int)) | 11 => (match j with | 0 => 21995063 | 1 => (-2469188658 : Int) | 2 => 0 | 3 => 0 | 4 => 0 | 5 => (-21995063 : Int) | _ => 2469188658) | 12 => (match j with | 0 => 30648155 | 1 => 176425166 | 2 => 176425166 | 3 => 111006456 | 4 => 145333402 | 5 => 145333402 | _ => (-694529496 : Int)) | 13 => (match j with | 0 => 51420276 | 1 => (-51420276 : Int) | 2 => 0 | 3 => 0 | 4 => 0 | 5 => (-530834667 : Int) | _ => 530834667) | 14 => (match j with | 0 => 109832632 | 1 => 96466153 | 2 => 104063834 | 3 => 115252789 | 4 => 83521395 | 5 => 116044404 | _ => (-598774756 : Int)) | _ => (match j with | 0 => (-12708953 : Int) | 1 => 0 | 2 => (-66940219 : Int) | 3 => 0 | 4 => 12708953 | 5 => 0 | _ => 66940219))
def r0SzM (i : Nat) : Nat := match i with | 0 => 1 | _ => 6
def s1SzM (i : Nat) : Nat := (match i with | 0 => 12 | 1 => 8 | 2 => 24 | 3 => 24 | 4 => 24 | 5 => 24 | _ => 24)
def r1SzM (i : Nat) : Nat := (match i with | 0 => 24 | 1 => 24 | 2 => 24 | 3 => 24 | 4 => 24 | 5 => 24 | 6 => 12 | 7 => 12 | 8 => 48 | 9 => 24 | 10 => 48 | 11 => 12 | 12 => 24 | 13 => 24 | 14 => 48 | _ => 24)
def t2SzM (i : Nat) : Nat := (match Nat.ble i 21 with | true => (match Nat.ble i 10 with | true => (match Nat.ble i 5 with | true => (match Nat.ble i 2 with | true => (match Nat.ble i 1 with | true => (match Nat.ble i 0 with | true => 6 | false => 24) | false => 12) | false => (match Nat.ble i 4 with | true => (match Nat.ble i 3 with | true => 24 | false => 24) | false => 48)) | false => (match Nat.ble i 8 with | true => (match Nat.ble i 7 with | true => (match Nat.ble i 6 with | true => 24 | false => 4) | false => 12) | false => (match Nat.ble i 9 with | true => 12 | false => 24))) | false => (match Nat.ble i 16 with | true => (match Nat.ble i 13 with | true => (match Nat.ble i 12 with | true => (match Nat.ble i 11 with | true => 12 | false => 48) | false => 48) | false => (match Nat.ble i 15 with | true => (match Nat.ble i 14 with | true => 48 | false => 12) | false => 24)) | false => (match Nat.ble i 19 with | true => (match Nat.ble i 18 with | true => (match Nat.ble i 17 with | true => 24 | false => 12) | false => 24) | false => (match Nat.ble i 20 with | true => 48 | false => 48)))) | false => (match Nat.ble i 32 with | true => (match Nat.ble i 27 with | true => (match Nat.ble i 24 with | true => (match Nat.ble i 23 with | true => (match Nat.ble i 22 with | true => 24 | false => 48) | false => 24) | false => (match Nat.ble i 26 with | true => (match Nat.ble i 25 with | true => 24 | false => 48) | false => 48)) | false => (match Nat.ble i 30 with | true => (match Nat.ble i 29 with | true => (match Nat.ble i 28 with | true => 48 | false => 48) | false => 48) | false => (match Nat.ble i 31 with | true => 48 | false => 48))) | false => (match Nat.ble i 38 with | true => (match Nat.ble i 35 with | true => (match Nat.ble i 34 with | true => (match Nat.ble i 33 with | true => 48 | false => 24) | false => 24) | false => (match Nat.ble i 37 with | true => (match Nat.ble i 36 with | true => 48 | false => 24) | false => 12)) | false => (match Nat.ble i 41 with | true => (match Nat.ble i 40 with | true => (match Nat.ble i 39 with | true => 48 | false => 12) | false => 24) | false => (match Nat.ble i 42 with | true => 24 | false => 24)))))
def s2SzM (i : Nat) : Nat := (match Nat.ble i 56 with | true => (match Nat.ble i 28 with | true => (match Nat.ble i 14 with | true => (match Nat.ble i 7 with | true => (match Nat.ble i 3 with | true => (match Nat.ble i 1 with | true => (match Nat.ble i 0 with | true => 24 | false => 12) | false => (match Nat.ble i 2 with | true => 48 | false => 48)) | false => (match Nat.ble i 5 with | true => (match Nat.ble i 4 with | true => 48 | false => 12) | false => (match Nat.ble i 6 with | true => 24 | false => 24))) | false => (match Nat.ble i 11 with | true => (match Nat.ble i 9 with | true => (match Nat.ble i 8 with | true => 12 | false => 24) | false => (match Nat.ble i 10 with | true => 48 | false => 48)) | false => (match Nat.ble i 13 with | true => (match Nat.ble i 12 with | true => 24 | false => 48) | false => 24))) | false => (match Nat.ble i 21 with | true => (match Nat.ble i 18 with | true => (match Nat.ble i 16 with | true => (match Nat.ble i 15 with | true => 24 | false => 48) | false => (match Nat.ble i 17 with | true => 48 | false => 48)) | false => (match Nat.ble i 20 with | true => (match Nat.ble i 19 with | true => 48 | false => 48) | false => 48)) | false => (match Nat.ble i 25 with | true => (match Nat.ble i 23 with | true => (match Nat.ble i 22 with | true => 48 | false => 48) | false => (match Nat.ble i 24 with | true => 24 | false => 24)) | false => (match Nat.ble i 27 with | true => (match Nat.ble i 26 with | true => 48 | false => 24) | false => 12)))) | false => (match Nat.ble i 42 with | true => (match Nat.ble i 35 with | true => (match Nat.ble i 32 with | true => (match Nat.ble i 30 with | true => (match Nat.ble i 29 with | true => 48 | false => 12) | false => (match Nat.ble i 31 with | true => 24 | false => 24)) | false => (match Nat.ble i 34 with | true => (match Nat.ble i 33 with | true => 24 | false => 12) | false => 6)) | false => (match Nat.ble i 39 with | true => (match Nat.ble i 37 with | true => (match Nat.ble i 36 with | true => 48 | false => 24) | false => (match Nat.ble i 38 with | true => 12 | false => 12)) | false => (match Nat.ble i 41 with | true => (match Nat.ble i 40 with | true => 12 | false => 24) | false => 48))) | false => (match Nat.ble i 49 with | true => (match Nat.ble i 46 with | true => (match Nat.ble i 44 with | true => (match Nat.ble i 43 with | true => 12 | false => 12) | false => (match Nat.ble i 45 with | true => 48 | false => 24)) | false => (match Nat.ble i 48 with | true => (match Nat.ble i 47 with | true => 48 | false => 48) | false => 48)) | false => (match Nat.ble i 53 with | true => (match Nat.ble i 51 with | true => (match Nat.ble i 50 with | true => 48 | false => 48) | false => (match Nat.ble i 52 with | true => 24 | false => 24)) | false => (match Nat.ble i 55 with | true => (match Nat.ble i 54 with | true => 24 | false => 48) | false => 24))))) | false => (match Nat.ble i 85 with | true => (match Nat.ble i 71 with | true => (match Nat.ble i 64 with | true => (match Nat.ble i 60 with | true => (match Nat.ble i 58 with | true => (match Nat.ble i 57 with | true => 24 | false => 48) | false => (match Nat.ble i 59 with | true => 48 | false => 24)) | false => (match Nat.ble i 62 with | true => (match Nat.ble i 61 with | true => 48 | false => 48) | false => (match Nat.ble i 63 with | true => 24 | false => 48))) | false => (match Nat.ble i 68 with | true => (match Nat.ble i 66 with | true => (match Nat.ble i 65 with | true => 48 | false => 24) | false => (match Nat.ble i 67 with | true => 48 | false => 48)) | false => (match Nat.ble i 70 with | true => (match Nat.ble i 69 with | true => 48 | false => 48) | false => 24))) | false => (match Nat.ble i 78 with | true => (match Nat.ble i 75 with | true => (match Nat.ble i 73 with | true => (match Nat.ble i 72 with | true => 24 | false => 48) | false => (match Nat.ble i 74 with | true => 48 | false => 48)) | false => (match Nat.ble i 77 with | true => (match Nat.ble i 76 with | true => 48 | false => 48) | false => 24)) | false => (match Nat.ble i 82 with | true => (match Nat.ble i 80 with | true => (match Nat.ble i 79 with | true => 48 | false => 48) | false => (match Nat.ble i 81 with | true => 48 | false => 48)) | false => (match Nat.ble i 84 with | true => (match Nat.ble i 83 with | true => 48 | false => 48) | false => 48)))) | false => (match Nat.ble i 99 with | true => (match Nat.ble i 92 with | true => (match Nat.ble i 89 with | true => (match Nat.ble i 87 with | true => (match Nat.ble i 86 with | true => 48 | false => 48) | false => (match Nat.ble i 88 with | true => 48 | false => 48)) | false => (match Nat.ble i 91 with | true => (match Nat.ble i 90 with | true => 48 | false => 24) | false => 48)) | false => (match Nat.ble i 96 with | true => (match Nat.ble i 94 with | true => (match Nat.ble i 93 with | true => 48 | false => 48) | false => (match Nat.ble i 95 with | true => 48 | false => 48)) | false => (match Nat.ble i 98 with | true => (match Nat.ble i 97 with | true => 24 | false => 12) | false => 12))) | false => (match Nat.ble i 106 with | true => (match Nat.ble i 103 with | true => (match Nat.ble i 101 with | true => (match Nat.ble i 100 with | true => 24 | false => 24) | false => (match Nat.ble i 102 with | true => 12 | false => 24)) | false => (match Nat.ble i 105 with | true => (match Nat.ble i 104 with | true => 24 | false => 48) | false => 24)) | false => (match Nat.ble i 110 with | true => (match Nat.ble i 108 with | true => (match Nat.ble i 107 with | true => 24 | false => 48) | false => (match Nat.ble i 109 with | true => 12 | false => 48)) | false => (match Nat.ble i 112 with | true => (match Nat.ble i 111 with | true => 24 | false => 48) | false => 12))))))
def pSzM (i : Nat) : Nat := (match Nat.ble i 43 with | true => (match Nat.ble i 21 with | true => (match Nat.ble i 10 with | true => (match Nat.ble i 5 with | true => (match Nat.ble i 2 with | true => (match Nat.ble i 1 with | true => (match Nat.ble i 0 with | true => 24 | false => 12) | false => 12) | false => (match Nat.ble i 4 with | true => (match Nat.ble i 3 with | true => 48 | false => 24) | false => 48)) | false => (match Nat.ble i 8 with | true => (match Nat.ble i 7 with | true => (match Nat.ble i 6 with | true => 12 | false => 24) | false => 24) | false => (match Nat.ble i 9 with | true => 48 | false => 24))) | false => (match Nat.ble i 16 with | true => (match Nat.ble i 13 with | true => (match Nat.ble i 12 with | true => (match Nat.ble i 11 with | true => 24 | false => 24) | false => 24) | false => (match Nat.ble i 15 with | true => (match Nat.ble i 14 with | true => 24 | false => 24) | false => 24)) | false => (match Nat.ble i 19 with | true => (match Nat.ble i 18 with | true => (match Nat.ble i 17 with | true => 48 | false => 24) | false => 24) | false => (match Nat.ble i 20 with | true => 24 | false => 24)))) | false => (match Nat.ble i 32 with | true => (match Nat.ble i 27 with | true => (match Nat.ble i 24 with | true => (match Nat.ble i 23 with | true => (match Nat.ble i 22 with | true => 48 | false => 24) | false => 48) | false => (match Nat.ble i 26 with | true => (match Nat.ble i 25 with | true => 48 | false => 24) | false => 48)) | false => (match Nat.ble i 30 with | true => (match Nat.ble i 29 with | true => (match Nat.ble i 28 with | true => 24 | false => 48) | false => 48) | false => (match Nat.ble i 31 with | true => 24 | false => 48))) | false => (match Nat.ble i 38 with | true => (match Nat.ble i 35 with | true => (match Nat.ble i 34 with | true => (match Nat.ble i 33 with | true => 48 | false => 48) | false => 24) | false => (match Nat.ble i 37 with | true => (match Nat.ble i 36 with | true => 24 | false => 24) | false => 48)) | false => (match Nat.ble i 41 with | true => (match Nat.ble i 40 with | true => (match Nat.ble i 39 with | true => 24 | false => 24) | false => 24) | false => (match Nat.ble i 42 with | true => 24 | false => 48))))) | false => (match Nat.ble i 65 with | true => (match Nat.ble i 54 with | true => (match Nat.ble i 49 with | true => (match Nat.ble i 46 with | true => (match Nat.ble i 45 with | true => (match Nat.ble i 44 with | true => 48 | false => 24) | false => 48) | false => (match Nat.ble i 48 with | true => (match Nat.ble i 47 with | true => 48 | false => 24) | false => 48)) | false => (match Nat.ble i 52 with | true => (match Nat.ble i 51 with | true => (match Nat.ble i 50 with | true => 48 | false => 24) | false => 48) | false => (match Nat.ble i 53 with | true => 48 | false => 48))) | false => (match Nat.ble i 60 with | true => (match Nat.ble i 57 with | true => (match Nat.ble i 56 with | true => (match Nat.ble i 55 with | true => 24 | false => 24) | false => 48) | false => (match Nat.ble i 59 with | true => (match Nat.ble i 58 with | true => 48 | false => 48) | false => 48)) | false => (match Nat.ble i 63 with | true => (match Nat.ble i 62 with | true => (match Nat.ble i 61 with | true => 24 | false => 48) | false => 48) | false => (match Nat.ble i 64 with | true => 24 | false => 24)))) | false => (match Nat.ble i 76 with | true => (match Nat.ble i 71 with | true => (match Nat.ble i 68 with | true => (match Nat.ble i 67 with | true => (match Nat.ble i 66 with | true => 24 | false => 24) | false => 48) | false => (match Nat.ble i 70 with | true => (match Nat.ble i 69 with | true => 24 | false => 24) | false => 24)) | false => (match Nat.ble i 74 with | true => (match Nat.ble i 73 with | true => (match Nat.ble i 72 with | true => 48 | false => 48) | false => 24) | false => (match Nat.ble i 75 with | true => 24 | false => 24))) | false => (match Nat.ble i 81 with | true => (match Nat.ble i 79 with | true => (match Nat.ble i 78 with | true => (match Nat.ble i 77 with | true => 48 | false => 24) | false => 24) | false => (match Nat.ble i 80 with | true => 24 | false => 48)) | false => (match Nat.ble i 84 with | true => (match Nat.ble i 83 with | true => (match Nat.ble i 82 with | true => 48 | false => 24) | false => 24) | false => (match Nat.ble i 85 with | true => 48 | false => 48))))))

def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => match Nat.beq x y with | true => ys | false => y :: eraseNat x ys
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: insertNat x ys
def insertSort : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (insertSort xs)
def listBeq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && listBeq xs ys
  | _, _ => false
def listMem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || listMem x ys
def invFrom (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (match Nat.blt y x with | true => 1 | false => 0) + invFrom x ys
def invList : List Nat → Nat
  | [] => 0
  | x :: xs => invFrom x xs + invList xs
def countLt (p : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (match Nat.blt y p with | true => 1 | false => 0) + countLt p ys
def permSignM (g : Nat) (xs : List Nat) : Int :=
  match invList (xs.map (ohNatM g)) % 2 with | 0 => 1 | _ => (-1 : Int)
def removeSignM (xs : List Nat) (p : Nat) : Int :=
  match countLt p xs % 2 with | 0 => 1 | _ => (-1 : Int)
def mkR0M (p : Nat) : List Nat := eraseNat p s0NatsM
def mkS1M (p q : Nat) : List Nat := insertNat q (eraseNat p s0NatsM)
def mkR1M (p1 p2 q : Nat) : List Nat := insertNat q (eraseNat p2 (eraseNat p1 s0NatsM))
def mkT2M (p q1 q2 : Nat) : List Nat := insertNat q1 (insertNat q2 (eraseNat p s0NatsM))
def mkS2M (p1 p2 q1 q2 : Nat) : List Nat := insertNat q1 (insertNat q2 (eraseNat p2 (eraseNat p1 s0NatsM)))
def rangeM (n : Nat) : List Nat :=
  let rec go (k : Nat) (acc : List Nat) : List Nat :=
    match k with | 0 => acc | k' + 1 => go k' (k' :: acc)
  go n []
def exCountM (s : List Nat) : Nat := (s.filter (fun x => !listMem x s0NatsM)).length
def outAddListM (r : List Nat) : List Nat :=
  (rangeM 27).filter (fun q => !listMem q r && Nat.ble (exCountM (insertNat q r)) 2)
def r1RemListM (s : List Nat) : List Nat :=
  s.filter (fun p => Nat.beq (exCountM (eraseNat p s)) 1)
def actHPs1 (g p q : Nat) : Nat × Nat := (ohNatM g p, ohNatM g q)
def actHPr1 (g p1 p2 q : Nat) : Nat × Nat × Nat :=
  let a := ohNatM g p1; let b := ohNatM g p2
  (match Nat.ble a b with | true => a | false => b, match Nat.ble a b with | true => b | false => a, ohNatM g q)
def actHPt2 (g p q1 q2 : Nat) : Nat × Nat × Nat :=
  let a := ohNatM g q1; let b := ohNatM g q2
  (ohNatM g p, match Nat.ble a b with | true => a | false => b, match Nat.ble a b with | true => b | false => a)
def actHPs2 (g p1 p2 q1 q2 : Nat) : Nat × Nat × Nat × Nat :=
  let a := ohNatM g p1; let b := ohNatM g p2
  let c := ohNatM g q1; let d := ohNatM g q2
  (match Nat.ble a b with | true => a | false => b, match Nat.ble a b with | true => b | false => a,
   match Nat.ble c d with | true => c | false => d, match Nat.ble c d with | true => d | false => c)
def packList (xs : List Nat) : Nat := xs.foldl (fun acc x => acc * 32 + (x + 1)) 0
def insertPairNat : (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | x, [] => [x]
  | (a, b), (c, d) :: ys =>
    match Nat.blt a c || (Nat.beq a c && Nat.ble b d) with
    | true => (a, b) :: (c, d) :: ys
    | false => (c, d) :: insertPairNat (a, b) ys
def sortPairs : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertPairNat x (sortPairs xs)
def insertNested : (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | x, [] => [x]
  | (a, l1), (b, l2) :: ys =>
    let le := match Nat.blt a b with | true => true | false => (Nat.beq a b && (
      let rec listLe : List Nat → List Nat → Bool
        | [], _ => true
        | _, [] => false
        | x :: xs, y :: ys => match Nat.blt x y with | true => true | false => Nat.beq x y && listLe xs ys
      listLe l1 l2))
    match le with
    | true => (a, l1) :: (b, l2) :: ys
    | false => (b, l2) :: insertNested (a, l1) ys
def sortNested : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | x :: xs => insertNested x (sortNested xs)
def pairDots (xs : List Nat) : List Nat :=
  let rec go : List Nat → List Nat
    | [] => []
    | a :: rest => rest.map (dotM a) ++ go rest
  insertSort (go xs)
def stateKeyM (H P : List Nat) : Nat :=
  let h_ns := insertSort (H.map normSqM)
  let p_ns := insertSort (P.map normSqM)
  let hh := pairDots H
  let pp := pairDots P
  let cross := sortNested (H.map (fun p => (normSqM p, insertSort (P.map (fun q => normSqM q * 7 + dotM p q)))))
  let cross_q := sortNested (P.map (fun q => (normSqM q, insertSort (H.map (fun p => normSqM p * 7 + dotM p q)))))
  let parts := h_ns ++ p_ns ++ hh ++ pp
    ++ cross.foldr (fun (a, cs) acc => a :: cs ++ acc) []
    ++ cross_q.foldr (fun (a, cs) acc => a :: cs ++ acc) []
  packList parts
def pKeyM (p0 : Nat) (H : List Nat) (q : Nat) : Nat :=
  let h_ns := insertSort (H.map normSqM)
  let hh := pairDots H
  let cross := sortPairs (H.map (fun p => (normSqM p, normSqM q * 7 + dotM p q)))
  let p0h := sortPairs (H.map (fun p => (normSqM p, dotM p0 p)))
  let parts := [normSqM p0, match listMem p0 H with | true => 1 | false => 0, normSqM q, dotM p0 q]
    ++ h_ns ++ hh
    ++ cross.foldr (fun (a, b) acc => a :: b :: acc) []
    ++ p0h.foldr (fun (a, b) acc => a :: b :: acc) []
  packList parts

def kineticM (xs : List Nat) : Nat :=
  let ns := xs.foldl (fun acc k => acc + normSqM k) 0
  let px := xs.foldl (fun acc k => acc + momX k) 0
  let py := xs.foldl (fun acc k => acc + momY k) 0
  let pz := xs.foldl (fun acc k => acc + momZ k) 0
  ((Int.ofNat ns) - 6 + px * px + py * py + pz * pz).toNat

-- Group-law checks for ohNatM, ohInvM, chiM, ohS0PosM
def checkOhGroup : Bool :=
  let gs := rangeM 48
  gs.all (fun g =>
    let ig := ohInvM g
    Nat.blt ig 48 &&
    (rangeM 27).all (fun k =>
      Nat.blt (ohNatM g k) 27 &&
      Nat.beq (ohNatM g (ohNatM ig k)) k && Nat.beq (ohNatM ig (ohNatM g k)) k) &&
    intBeq (chiM g) (permSignM g s0NatsM) &&
    (rangeM 7).all (fun i => Nat.blt (ohS0PosM g i) 7 && Nat.beq (s0At (ohS0PosM g i)) (ohNatM g (s0At i))))

def checkFiveInvAvg : Bool :=
  let cls (x y : Nat) : Nat :=
    match Nat.beq x 3, Nat.beq y 3 with
    | true, true => 0
    | true, false => 1
    | false, true => 2
    | false, false =>
      match Nat.beq x y, Nat.beq (x + y) 6 with
      | true, _ => 3
      | false, true => 4
      | false, false => 5
  let exp (c : Nat) : Nat :=
    match c with | 0 => 48 | 1 => 8 | 2 => 8 | 3 => 8 | 4 => 8 | _ => 2
  -- Verify ohS0PosM acts transitively with exact counts on all 6 classes (only 49×48=2352 steps!)
  let okRep (a b : Nat) : Bool :=
    let ca := cls a b
    let cnt (i j : Nat) : Nat := (rangeM 48).foldl (fun acc g =>
      match Nat.beq (ohS0PosM g a) i && Nat.beq (ohS0PosM g b) j with
      | true => acc + 1 | false => acc) 0
    (rangeM 7).all (fun i => (rangeM 7).all (fun j =>
      Nat.beq (cnt i j) (match Nat.beq (cls i j) ca with | true => exp ca | false => 0)))
  okRep 3 3 && okRep 3 0 && okRep 0 3 && okRep 0 0 && okRep 0 6 && okRep 0 1 &&
  (rangeM 7).all (fun a => (rangeM 7).all (fun b =>
    (rangeM 48).any (fun g =>
      let i := ohS0PosM g a; let j := ohS0PosM g b
      match cls a b with
      | 0 => Nat.beq i 3 && Nat.beq j 3
      | 1 => Nat.beq i 3 && Nat.beq j 0
      | 2 => Nat.beq i 0 && Nat.beq j 3
      | 3 => Nat.beq i 0 && Nat.beq j 0
      | 4 => Nat.beq i 0 && Nat.beq j 6
      | _ => Nat.beq i 0 && Nat.beq j 1)))

def checkOhNatVsParam : Bool :=
  (rangeM 48).all (fun g =>
    let ((p0, p1, p2), sid) := ohParam g
    (rangeM 27).all (fun k =>
      let m (ax : Nat) : Int := match ax with | 0 => momX k | 1 => momY k | _ => momZ k
      let fl (ax : Nat) (v : Int) : Int := match (sid / (2 ^ ax)) % 2 with | 0 => v | _ => -v
      let q0 := (fl 0 (m p0) + 1).toNat
      let q1 := (fl 1 (m p1) + 1).toNat
      let q2 := (fl 2 (m p2) + 1).toNat
      Nat.beq (ohNatM g k) (q0 + 3 * q1 + 9 * q2)))

-- Orbit checks: strictly increasing keys, sz * stab = 48, sum sz = total
def stabCountHP1 (H P : List Nat) : Nat :=
  (rangeM 48).foldl (fun acc g =>
    match listBeq (insertSort (H.map (ohNatM g))) H && listBeq (insertSort (P.map (ohNatM g))) P with
    | true => acc + 1 | false => acc) 0
def stabCountP (p0 : Nat) (H : List Nat) (q : Nat) : Nat :=
  (rangeM 48).foldl (fun acc g =>
    match Nat.beq (ohNatM g p0) p0 && listBeq (insertSort (H.map (ohNatM g))) H && Nat.beq (ohNatM g q) q with
    | true => acc + 1 | false => acc) 0
def checkKeysStrict : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && checkKeysStrict (b :: rest)

def checkKineticS1S2 : Bool :=
  (rangeM 7).all (fun i => let (p, q) := s1GetM i; listMem (kineticM (mkS1M p q)) [2, 4, 6, 8]) &&
  (rangeM 114).all (fun i => let (p1, p2, q1, q2) := s2GetM i; listMem (kineticM (mkS2M p1 p2 q1 q2)) [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22])

def checkR0Orbs : Bool :=
  let ks := (rangeM 2).map (fun i => let p := r0GetM i; stateKeyM [p] [])
  checkKeysStrict ks &&
  Nat.beq ((rangeM 2).foldl (fun a i => a + r0SzM i) 0) 7 &&
  (rangeM 2).all (fun i => let p := r0GetM i; listMem p s0NatsM && Nat.beq (r0SzM i * stabCountHP1 [p] []) 48)

def checkS1Orbs : Bool :=
  let ks := (rangeM 7).map (fun i => let (p, q) := s1GetM i; stateKeyM [p] [q])
  checkKeysStrict ks &&
  Nat.beq ((rangeM 7).foldl (fun a i => a + s1SzM i) 0) 140 &&
  (rangeM 7).all (fun i => let (p, q) := s1GetM i; listMem p s0NatsM && listMem q outNatsM && Nat.beq (s1SzM i * stabCountHP1 [p] [q]) 48)

def checkR1Orbs : Bool :=
  let ks := (rangeM 16).map (fun i => let (p1, p2, q, _) := r1GetM i; stateKeyM [p1, p2] [q])
  checkKeysStrict ks &&
  Nat.beq ((rangeM 16).foldl (fun a i => a + r1SzM i) 0) 420 &&
  (rangeM 16).all (fun i => let (p1, p2, q, w) := r1GetM i;
    Nat.blt p1 p2 && listMem p1 s0NatsM && listMem p2 s0NatsM && listMem q outNatsM &&
    intBle 1 w && Nat.beq (r1SzM i * stabCountHP1 [p1, p2] [q]) 48)

def checkT2Orbs : Bool :=
  let ks := (rangeM 44).map (fun i => let (p, q1, q2, _) := t2GetM i; stateKeyM [p] [q1, q2])
  checkKeysStrict ks &&
  Nat.beq ((rangeM 44).foldl (fun a i => a + t2SzM i) 0) 1330 &&
  (rangeM 44).all (fun i => let (p, q1, q2, _) := t2GetM i;
    listMem p s0NatsM && Nat.blt q1 q2 && listMem q1 outNatsM && listMem q2 outNatsM &&
    Nat.beq (t2SzM i * stabCountHP1 [p] [q1, q2]) 48)

def checkS2Orbs : Bool :=
  let ks := (rangeM 114).map (fun i => let (p1, p2, q1, q2) := s2GetM i; stateKeyM [p1, p2] [q1, q2])
  checkKeysStrict ks &&
  Nat.beq ((rangeM 114).foldl (fun a i => a + s2SzM i) 0) 3990 &&
  (rangeM 114).all (fun i => let (p1, p2, q1, q2) := s2GetM i;
    Nat.blt p1 p2 && listMem p1 s0NatsM && listMem p2 s0NatsM &&
    Nat.blt q1 q2 && listMem q1 outNatsM && listMem q2 outNatsM &&
    Nat.beq (s2SzM i * stabCountHP1 [p1, p2] [q1, q2]) 48)

def checkPOrbs : Bool :=
  let ks := (rangeM 87).map (fun i => let (p0, p1, p2, q, _) := pGetM i; pKeyM p0 [p1, p2] q)
  checkKeysStrict ks &&
  Nat.beq ((rangeM 87).foldl (fun a i => a + pSzM i) 0) 2940 &&
  (rangeM 87).all (fun i => let (p0, p1, p2, q, _) := pGetM i;
    listMem p0 s0NatsM && Nat.blt p1 p2 && listMem p1 s0NatsM && listMem p2 s0NatsM &&
    listMem q outNatsM && Nat.beq (pSzM i * stabCountP p0 [p1, p2] q) 48)

-- Stabilizer sign invariance checks for v2 (S1, S2), u0 (T2), P (P_orbs)!
-- If val = 0, stabilizer invariance is automatic; if val ≠ 0, check chi(g)*permSign(g, S) = 1 (or permSign(g,r0)*permSign(g,r1)=1).
def stabSignS (s : List Nat) (H P : List Nat) (val : Int) : Bool :=
  match intBeq val 0 with
  | true => true
  | false => (rangeM 48).all (fun g =>
    match listBeq (insertSort (H.map (ohNatM g))) H && listBeq (insertSort (P.map (ohNatM g))) P with
    | false => true
    | true => intBeq (chiM g * permSignM g s) 1)

def stabSignP (p0 : Nat) (H : List Nat) (q : Nat) (val : Int) : Bool :=
  match intBeq val 0 with
  | true => true
  | false =>
    let r0 := mkR0M p0
    let r1 := mkR1M (H.headD 0) (H.getD 1 0) q
    (rangeM 48).all (fun g =>
      match Nat.beq (ohNatM g p0) p0 && listBeq (insertSort (H.map (ohNatM g))) H && Nat.beq (ohNatM g q) q with
      | false => true
      | true => intBeq (permSignM g r0 * permSignM g r1) 1)

def checkStabV2S1 : Bool := (rangeM 7).all (fun i => let (p, q) := s1GetM i; stabSignS (mkS1M p q) [p] [q] (v2S1M i))
def checkStabV2S2 : Bool := (rangeM 114).all (fun i => let (p1, p2, q1, q2) := s2GetM i; stabSignS (mkS2M p1 p2 q1 q2) [p1, p2] [q1, q2] (v2S2M i))
def checkStabU0T2 : Bool := (rangeM 44).all (fun i => let (p, q1, q2, u) := t2GetM i; stabSignS (mkT2M p q1 q2) [p] [q1, q2] u)
def checkStabP : Bool := (rangeM 87).all (fun i => let (p0, p1, p2, q, v) := pGetM i; stabSignP p0 [p1, p2] q v)

def checkStabRho : Bool :=
  (rangeM 16).all (fun idx =>
    let (p1, p2, q0, _) := r1GetM idx
    let r := mkR1M p1 p2 q0
    (rangeM 48).all (fun g =>
      match listBeq (insertSort ([p1, p2].map (ohNatM g))) [p1, p2] && Nat.beq (ohNatM g q0) q0 with
      | false => true
      | true =>
        let cf := chiM g * permSignM g r
        (rangeM 7).all (fun i => intBeq (rhoGetM idx (ohS0PosM g i)) (cf * rhoGetM idx i))))

-- Fast evaluators using witnesses
def evalV2Wit (s : List Nat) (p1 p2 q1 q2 k idx g : Nat) : Int :=
  match k with
  | 0 => v2S0M
  | 1 =>
    let (a, b) := s1GetM idx
    let (u, v) := actHPs1 g p1 q1
    match Nat.beq u a && Nat.beq v b with
    | true => chiM g * permSignM g s * v2S1M idx
    | false => 0
  | _ =>
    let (a, b, c, d) := s2GetM idx
    let (u1, u2, v1, v2) := actHPs2 g p1 p2 q1 q2
    match Nat.beq u1 a && Nat.beq u2 b && Nat.beq v1 c && Nat.beq v2 d with
    | true => chiM g * permSignM g s * v2S2M idx
    | false => 0

def evalPM (r0 r1 : List Nat) (i p1 p2 q ip gp : Nat) : Int :=
  let (a, b, c, d, v) := pGetM ip
  let (u1, u2, w) := actHPr1 gp p1 p2 q
  match Nat.beq (ohNatM gp (s0At i)) a && Nat.beq u1 b && Nat.beq u2 c && Nat.beq w d with
  | true => permSignM gp r0 * permSignM gp r1 * v
  | false => 0

def evalU0M (t : List Nat) (p q1 q2 it gt : Nat) : Int :=
  let (a, b, c, u) := t2GetM it
  let (x, y, z) := actHPt2 gt p q1 q2
  match Nat.beq x a && Nat.beq y b && Nat.beq z c with
  | true => permSignM gt t * chiM gt * u
  | false => 0

def evalWM (p1 p2 q ri gi : Nat) : Int :=
  let (a, b, c, w) := r1GetM ri
  let (u1, u2, v) := actHPr1 gi p1 p2 q
  match Nat.beq u1 a && Nat.beq u2 b && Nat.beq v c with
  | true => w
  | false => 0

-- Compact checker helpers
def chkS1N1One (idx : Nat) (wits : List (Nat × List (Nat × Nat))) (exp : List Int) : Bool :=
  let (p, q) := s1GetM idx
  let s := mkS1M p q
  let okW := listBeq (insertSort (wits.map (·.1))) (eraseNat q s) &&
    wits.all (fun (pq, cols) =>
      let (h1, h2) := match Nat.ble p pq with | true => (p, pq) | false => (pq, p)
      Nat.blt h1 h2 && listMem h1 s0NatsM && listMem h2 s0NatsM &&
      Nat.beq cols.length 7 && (rangeM 7).all (fun i =>
        let (ip, gp) := cols.getD i (0, 0)
        let (a, b, c, d, _) := pGetM ip
        let (u1, u2, w) := actHPr1 gp h1 h2 q
        Nat.blt ip 87 && Nat.blt gp 48 &&
        Nat.beq (ohNatM gp (s0At i)) a && Nat.beq u1 b && Nat.beq u2 c && Nat.beq w d))
  let r1Terms (i : Nat) : Int :=
    wits.foldl (fun acc (pq, cols) =>
      let (ip, gp) := cols.getD i (0, 0)
      let r := eraseNat pq s
      let (h1, h2) := match Nat.ble p pq with | true => (p, pq) | false => (pq, p)
      acc + removeSignM s pq * evalPM (mkR0M (s0At i)) r i h1 h2 q ip gp) 0
  let okVals := (rangeM 7).all (fun i =>
    let r0term := match Nat.beq (s0At i) p with | true => removeSignM s q * 10000 | false => 0
    intBeq (sgnS0 i * (r0term + r1Terms i)) (exp.getD i 0))
  okW && okVals

def chkS2N2One (idx : Nat) (p1 p2 q1 q2 : Nat)
    (cols0 cols1 : List (Nat × Nat))
    (t0p t0i t0g t1p t1i t1g : Nat) : Bool :=
  let (a1, a2, b1, b2) := s2GetM idx
  let s := mkS2M p1 p2 q1 q2
  let r0 := eraseNat q1 s
  let r1 := eraseNat q2 s
  let rs0 := 1000 * removeSignM s q1
  let rs1 := 1000 * removeSignM s q2
  let t0 := insertNat t0p s
  let t1 := insertNat t1p s
  let tv := removeSignM t0 t0p * evalU0M t0 p2 q1 q2 t0i t0g
          + removeSignM t1 t1p * evalU0M t1 p1 q1 q2 t1i t1g
  let okT (p : Nat) (it gt : Nat) : Bool :=
    let (a, b, c, _) := t2GetM it
    let (x, y, z) := actHPt2 gt p q1 q2
    Nat.blt it 44 && Nat.blt gt 48 && Nat.beq x a && Nat.beq y b && Nat.beq z c
  let okCols (cols : List (Nat × Nat)) (q : Nat) : Bool :=
    (rangeM 7).all (fun i =>
      let (ip, gp) := cols.getD i (0, 0)
      let (a, b, c, d, _) := pGetM ip
      let (u1, u2, w) := actHPr1 gp p1 p2 q
      Nat.blt ip 87 && Nat.blt gp 48 &&
      Nat.beq (ohNatM gp (s0At i)) a && Nat.beq u1 b && Nat.beq u2 c && Nat.beq w d)
  Nat.beq a1 p1 && Nat.beq a2 p2 && Nat.beq b1 q1 && Nat.beq b2 q2 &&
  Nat.beq t0p p1 && Nat.beq t1p p2 &&
  okT p2 t0i t0g && okT p1 t1i t1g &&
  okCols cols0 q2 && okCols cols1 q1 &&
  (rangeM 7).all (fun i =>
    let (ip0, gp0) := cols0.getD i (0, 0)
    let (ip1, gp1) := cols1.getD i (0, 0)
    intBeq (sgnS0 i * (rs0 * evalPM (mkR0M (s0At i)) r0 i p1 p2 q2 ip0 gp0
                     + rs1 * evalPM (mkR0M (s0At i)) r1 i p1 p2 q1 ip1 gp1
                     - tv * e0At i)) (s2N2M idx i))

def chkR1WOne (rIdx wr : Nat) (nbrs : List (Nat × Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Nat × Nat))) : Bool :=
  let (p1, p2, q0, wtab) := r1GetM rIdx
  let r := mkR1M p1 p2 q0
  let bsum := nbrs.foldl (fun a (_, _, _, b, _) => a + b) 0
  intBeq (Int.ofNat wr) wtab &&
  listBeq (nbrs.map (·.1)) (outAddListM r) &&
  Nat.ble bsum (992 * wr * 1000) &&
  nbrs.all (fun (q, ex, den, b, rps) =>
    let s := insertNat q r
    let k := kineticM s
    let expDen := match ex with | 1 => 11 * (100 * k + 179) | _ => 1100 * k + 919
    let okEx := (Nat.beq ex 1 || Nat.beq ex 2) && Nat.beq ex (exCountM s) && Nat.beq den expDen
    let okRps := listBeq (rps.map (·.1)) (r1RemListM s) && rps.all (fun (p, h1, h2, pt, ri, gi) =>
      let (a, bb, c, _) := r1GetM ri
      let (u1, u2, v) := actHPr1 gi h1 h2 pt
      Nat.blt h1 h2 && listMem h1 s0NatsM && listMem h2 s0NatsM && listMem pt outNatsM &&
      Nat.blt ri 16 && Nat.blt gi 48 && listBeq (eraseNat p s) (mkR1M h1 h2 pt) &&
      Nat.beq u1 a && Nat.beq u2 bb && Nat.beq v c)
    let wsum : Int := rps.foldl (fun a (_, h1, h2, pt, ri, gi) => a + evalWM h1 h2 pt ri gi) 0
    okEx && okRps && intBle (150 * wsum * 1000000) (Int.ofNat (b * den)))

def chkRhoNbr (r : List Nat) (p1 p2 q0 : Nat)
    (q ex si gs den : Nat) (qlos : List Int) : Bool :=
  let s := insertNat q r
  let rs := removeSignM s q
  let cf := chiM gs * permSignM gs s
  match ex with
  | 1 =>
    let (a, b) := s1GetM si
    let hp := match Nat.beq q p1 with | true => p2 | false => p1
    let (u, v) := actHPs1 gs hp q0
    Nat.beq u a && Nat.beq v b && (rangeM 7).all (fun i =>
      let num := -rs * 15000000000 * (cf * s1N1M si (ohS0PosM gs i))
      let qlo := qlos.getD i 0
      intBle (qlo * Int.ofNat den) num && intBle num ((qlo + 1) * Int.ofNat den))
  | _ =>
    let (a, b, c, d) := s2GetM si
    let (v1, v2) := match Nat.ble q0 q with | true => (q0, q) | false => (q, q0)
    let (u1, u2, w1, w2) := actHPs2 gs p1 p2 v1 v2
    Nat.beq u1 a && Nat.beq u2 b && Nat.beq w1 c && Nat.beq w2 d &&
    (rangeM 7).all (fun i =>
      let num := -rs * 15000000 * (cf * s2N2M si (ohS0PosM gs i))
      let qlo := qlos.getD i 0
      intBle (qlo * Int.ofNat den) num && intBle num ((qlo + 1) * Int.ofNat den))

def chkRhoRep (rIdx : Nat) (pWits : List (Nat × Nat))
    (nbrs : List (Nat × Nat × Nat × Nat × Nat × List Int)) : Bool :=
  let (p1, p2, q0, _) := r1GetM rIdx
  let r := mkR1M p1 p2 q0
  listBeq (nbrs.map (·.1)) (outAddListM r) &&
  Nat.beq pWits.length 7 &&
  (rangeM 7).all (fun i =>
    let (ip, gp) := pWits.getD i (0, 0)
    let (a, b, c, d, _) := pGetM ip
    let (u1, u2, w) := actHPr1 gp p1 p2 q0
    Nat.blt ip 87 && Nat.blt gp 48 &&
    Nat.beq (ohNatM gp (s0At i)) a && Nat.beq u1 b && Nat.beq u2 c && Nat.beq w d) &&
  nbrs.all (fun (q, ex, si, gs, den, qlos) =>
    let s := insertNat q r
    let k := kineticM s
    let expDen := match ex with | 1 => 11 * (100 * k + 179) | _ => 1100 * k + 919
    let okBnd := match ex with | 1 => Nat.blt si 7 | _ => Nat.blt si 114
    (Nat.beq ex 1 || Nat.beq ex 2) && Nat.beq ex (exCountM s) && Nat.beq den expDen &&
    okBnd && Nat.blt gs 48 && chkRhoNbr r p1 p2 q0 q ex si gs den qlos) &&
  (rangeM 7).all (fun i =>
    let (ip, gp) := pWits.getD i (0, 0)
    let pv := sgnS0 i * evalPM (mkR0M (s0At i)) r i p1 p2 q0 ip gp * 100000000
    let lo := nbrs.foldl (fun a (_, _, _, _, _, qs) => a + qs.getD i 0) pv
    let hi := nbrs.foldl (fun a (_, _, _, _, _, qs) => a + qs.getD i 0 + 1) pv
    let mid := rhoGetM rIdx i
    intBle (mid - 16) lo && intBle hi (mid + 16))

def fiveInvRaw (v : Nat → Int) : Int × Int × Int × Int × Int :=
  let s := v 0 + v 1 + v 2 + v 4 + v 5 + v 6
  let sq := v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 4 * v 4 + v 5 * v 5 + v 6 * v 6
  let op := 2 * (v 0 * v 6 + v 1 * v 5 + v 2 * v 4)
  (v 3 * v 3, v 3 * s, sq, op, s * s - sq - op)

def add5 (sz : Nat) (acc fv : Int × Int × Int × Int × Int) : Int × Int × Int × Int × Int :=
  let z := Int.ofNat sz
  (acc.1 + z * fv.1, acc.2.1 + z * fv.2.1, acc.2.2.1 + z * fv.2.2.1,
   acc.2.2.2.1 + z * fv.2.2.2.1, acc.2.2.2.2 + z * fv.2.2.2.2)

def eq5 (a b : Int × Int × Int × Int × Int) : Bool :=
  intBeq a.1 b.1 && intBeq a.2.1 b.2.1 && intBeq a.2.2.1 b.2.2.1 &&
  intBeq a.2.2.2.1 b.2.2.2.1 && intBeq a.2.2.2.2 b.2.2.2.2

def checkBucketS1 (K : Nat) (exp : Int × Int × Int × Int × Int) : Bool :=
  let acc := (rangeM 7).foldl (fun a i =>
    let (p, q) := s1GetM i
    match Nat.beq (kineticM (mkS1M p q)) K with
    | true => add5 (s1SzM i) a (fiveInvRaw (s1N1M i))
    | false => a) (0, 0, 0, 0, 0)
  eq5 acc exp

def checkBucketS2 (K : Nat) (exp : Int × Int × Int × Int × Int) : Bool :=
  let acc := (rangeM 114).foldl (fun a i =>
    let (p1, p2, q1, q2) := s2GetM i
    match Nat.beq (kineticM (mkS2M p1 p2 q1 q2)) K with
    | true => add5 (s2SzM i) a (fiveInvRaw (s2N2M i))
    | false => a) (0, 0, 0, 0, 0)
  eq5 acc exp

def checkBucketP (pWitsAll : List (List (Nat × Nat))) (exp : Int × Int × Int × Int × Int) : Bool :=
  let okAll := (rangeM 16).all (fun idx =>
    let (p1, p2, q0, _) := r1GetM idx
    let pw := pWitsAll.getD idx []
    (rangeM 7).all (fun i =>
      let (ip, gp) := pw.getD i (0, 0)
      let (a, b, c, d, _) := pGetM ip
      let (u1, u2, w) := actHPr1 gp p1 p2 q0
      Nat.blt ip 87 && Nat.blt gp 48 &&
      Nat.beq (ohNatM gp (s0At i)) a && Nat.beq u1 b && Nat.beq u2 c && Nat.beq w d))
  let acc := (rangeM 16).foldl (fun a idx =>
    let (p1, p2, q0, _) := r1GetM idx
    let r := mkR1M p1 p2 q0
    let pw := pWitsAll.getD idx []
    let pv (i : Nat) : Int :=
      let (ip, gp) := pw.getD i (0, 0)
      sgnS0 i * evalPM (mkR0M (s0At i)) r i p1 p2 q0 ip gp
    add5 (r1SzM idx) a (fiveInvRaw pv)) (0, 0, 0, 0, 0)
  okAll && eq5 acc exp

def checkBucketU (exp : Int × Int × Int × Int × Int) : Bool :=
  let acc := (rangeM 44).foldl (fun a idx =>
    let (_, _, _, u) := t2GetM idx
    add5 (t2SzM idx) a (fiveInvRaw (fun i => u * (sgnS0 i * e0At i)))) (0, 0, 0, 0, 0)
  eq5 acc exp

def checkBucketRho (exp : Int × Int × Int × Int × Int) : Bool :=
  let acc := (rangeM 16).foldl (fun a idx =>
    add5 (r1SzM idx) a (fiveInvRaw (rhoGetM idx))) (0, 0, 0, 0, 0)
  eq5 acc exp


def chkV2A (r : List Nat) (exp : Int) (ws : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  listBeq (ws.map (·.1)) (outAddListM r) &&
  ws.all (fun (q, p1, p2, q1, q2, k, si, g) =>
    let s := insertNat q r
    Nat.blt g 48 && (match k with
      | 0 => listBeq s s0NatsM
      | 1 =>
        let (a, b) := s1GetM si; let (u, v) := actHPs1 g p1 q1
        Nat.blt si 7 && listMem p1 s0NatsM && listMem q1 outNatsM && listBeq s (mkS1M p1 q1) && Nat.beq u a && Nat.beq v b
      | _ =>
        let (a, b, c, d) := s2GetM si; let (u1, u2, v1, v2) := actHPs2 g p1 p2 q1 q2
        Nat.blt si 114 && listMem p1 s0NatsM && listMem p2 s0NatsM && Nat.blt p1 p2 &&
        listMem q1 outNatsM && listMem q2 outNatsM && Nat.blt q1 q2 &&
        listBeq s (mkS2M p1 p2 q1 q2) && Nat.beq u1 a && Nat.beq u2 b && Nat.beq v1 c && Nat.beq v2 d)) &&
  intBeq (ws.foldl (fun a (q, p1, p2, q1, q2, k, si, g) =>
    let s := insertNat q r
    a + removeSignM s q * evalV2Wit s p1 p2 q1 q2 k si g) 0) exp

def chkV2B (t : List Nat) (exp : Int) (ws : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  listBeq (ws.map (·.1)) (s0NatsM.filter (fun p => listMem p t)) &&
  ws.all (fun (p, p1, p2, q1, q2, k, si, g) =>
    let (a, b, c, d) := s2GetM si; let (u1, u2, v1, v2) := actHPs2 g p1 p2 q1 q2
    Nat.beq k 2 && Nat.blt si 114 && Nat.blt g 48 &&
    listMem p1 s0NatsM && listMem p2 s0NatsM && Nat.blt p1 p2 &&
    listMem q1 outNatsM && listMem q2 outNatsM && Nat.blt q1 q2 &&
    listBeq (eraseNat p t) (mkS2M p1 p2 q1 q2) &&
    Nat.beq u1 a && Nat.beq u2 b && Nat.beq v1 c && Nat.beq v2 d) &&
  intBeq (ws.foldl (fun a (p, p1, p2, q1, q2, k, si, g) =>
    let s := eraseNat p t
    a + removeSignM t p * evalV2Wit s p1 p2 q1 q2 k si g) 0) exp

def r0V2ValM (i : Nat) : Int := (match i with | 0 => (-7303 : Int) | _ => 8287)
def r1V2ValM (i : Nat) : Int := (match i with | 0 => (-72 : Int) | 1 => (-5 : Int) | 2 => (-258 : Int) | 3 => (-40 : Int) | 4 => (-95 : Int) | 5 => 391 | 6 => 0 | 7 => 0 | 8 => (-85 : Int) | 9 => 336 | 10 => 279 | 11 => 0 | 12 => 164 | 13 => 0 | 14 => 143 | _ => 0)
def t2V2ValM (i : Nat) : Int := (match Nat.ble i 21 with | true => (match Nat.ble i 10 with | true => (match Nat.ble i 5 with | true => (match Nat.ble i 2 with | true => (match Nat.ble i 1 with | true => (match Nat.ble i 0 with | true => 0 | false => 0) | false => 0) | false => (match Nat.ble i 4 with | true => (match Nat.ble i 3 with | true => 0 | false => (-3 : Int)) | false => (-3 : Int))) | false => (match Nat.ble i 8 with | true => (match Nat.ble i 7 with | true => (match Nat.ble i 6 with | true => (-3 : Int) | false => 0) | false => 0) | false => (match Nat.ble i 9 with | true => 0 | false => 69))) | false => (match Nat.ble i 16 with | true => (match Nat.ble i 13 with | true => (match Nat.ble i 12 with | true => (match Nat.ble i 11 with | true => 0 | false => (-11 : Int)) | false => (-51 : Int)) | false => (match Nat.ble i 15 with | true => (match Nat.ble i 14 with | true => 52 | false => 0) | false => (-39 : Int))) | false => (match Nat.ble i 19 with | true => (match Nat.ble i 18 with | true => (match Nat.ble i 17 with | true => 0 | false => 0) | false => 0) | false => (match Nat.ble i 20 with | true => 7 | false => 29)))) | false => (match Nat.ble i 32 with | true => (match Nat.ble i 27 with | true => (match Nat.ble i 24 with | true => (match Nat.ble i 23 with | true => (match Nat.ble i 22 with | true => 0 | false => 30) | false => (-3 : Int)) | false => (match Nat.ble i 26 with | true => (match Nat.ble i 25 with | true => (-22 : Int) | false => 41) | false => 5)) | false => (match Nat.ble i 30 with | true => (match Nat.ble i 29 with | true => (match Nat.ble i 28 with | true => (-20 : Int) | false => 0) | false => (-16 : Int)) | false => (match Nat.ble i 31 with | true => (-26 : Int) | false => (-18 : Int)))) | false => (match Nat.ble i 38 with | true => (match Nat.ble i 35 with | true => (match Nat.ble i 34 with | true => (match Nat.ble i 33 with | true => 5 | false => 2) | false => 11) | false => (match Nat.ble i 37 with | true => (match Nat.ble i 36 with | true => (-11 : Int) | false => 20) | false => 0)) | false => (match Nat.ble i 41 with | true => (match Nat.ble i 40 with | true => (match Nat.ble i 39 with | true => (-14 : Int) | false => 0) | false => 0) | false => (match Nat.ble i 42 with | true => (-10 : Int) | false => 0)))))
def checkR0V2 : Bool := chkV2A (mkR0M 13) (r0V2ValM 0) [(0, 13, 0, 0, 0, 1, 1, 0), (1, 13, 0, 1, 0, 1, 0, 0), (2, 13, 0, 2, 0, 1, 1, 1), (3, 13, 0, 3, 0, 1, 0, 16), (5, 13, 0, 5, 0, 1, 0, 18), (6, 13, 0, 6, 0, 1, 1, 2), (7, 13, 0, 7, 0, 1, 0, 2), (8, 13, 0, 8, 0, 1, 1, 3), (9, 13, 0, 9, 0, 1, 0, 32), (11, 13, 0, 11, 0, 1, 0, 34), (13, 0, 0, 0, 0, 0, 0, 0), (15, 13, 0, 15, 0, 1, 0, 36), (17, 13, 0, 17, 0, 1, 0, 38), (18, 13, 0, 18, 0, 1, 1, 4), (19, 13, 0, 19, 0, 1, 0, 4), (20, 13, 0, 20, 0, 1, 1, 5), (21, 13, 0, 21, 0, 1, 0, 20), (23, 13, 0, 23, 0, 1, 0, 22), (24, 13, 0, 24, 0, 1, 1, 6), (25, 13, 0, 25, 0, 1, 0, 6), (26, 13, 0, 26, 0, 1, 1, 7)] && chkV2A (mkR0M 22) (r0V2ValM 1) [(0, 22, 0, 0, 0, 1, 5, 0), (1, 22, 0, 1, 0, 1, 2, 0), (2, 22, 0, 2, 0, 1, 5, 1), (3, 22, 0, 3, 0, 1, 2, 16), (5, 22, 0, 5, 0, 1, 2, 18), (6, 22, 0, 6, 0, 1, 5, 2), (7, 22, 0, 7, 0, 1, 2, 2), (8, 22, 0, 8, 0, 1, 5, 3), (9, 22, 0, 9, 0, 1, 3, 0), (11, 22, 0, 11, 0, 1, 3, 1), (15, 22, 0, 15, 0, 1, 3, 2), (17, 22, 0, 17, 0, 1, 3, 3), (18, 22, 0, 18, 0, 1, 6, 0), (19, 22, 0, 19, 0, 1, 4, 0), (20, 22, 0, 20, 0, 1, 6, 1), (21, 22, 0, 21, 0, 1, 4, 16), (22, 0, 0, 0, 0, 0, 0, 0), (23, 22, 0, 23, 0, 1, 4, 18), (24, 22, 0, 24, 0, 1, 6, 2), (25, 22, 0, 25, 0, 1, 4, 2), (26, 22, 0, 26, 0, 1, 6, 3)]
def checkR1V2 : Bool := chkV2A (mkR1M 13 22 1) (r1V2ValM 0) [(0, 13, 22, 0, 1, 2, 23, 0), (2, 13, 22, 1, 2, 2, 23, 1), (3, 13, 22, 1, 3, 2, 9, 0), (5, 13, 22, 1, 5, 2, 9, 1), (6, 13, 22, 1, 6, 2, 17, 16), (7, 13, 22, 1, 7, 2, 5, 16), (8, 13, 22, 1, 8, 2, 17, 18), (9, 13, 22, 1, 9, 2, 10, 0), (11, 13, 22, 1, 11, 2, 10, 1), (13, 22, 0, 1, 0, 1, 2, 0), (15, 13, 22, 1, 15, 2, 2, 17), (17, 13, 22, 1, 17, 2, 2, 19), (18, 13, 22, 1, 18, 2, 18, 0), (19, 13, 22, 1, 19, 2, 6, 0), (20, 13, 22, 1, 20, 2, 18, 1), (21, 13, 22, 1, 21, 2, 3, 16), (22, 13, 0, 1, 0, 1, 0, 0), (23, 13, 22, 1, 23, 2, 3, 18), (24, 13, 22, 1, 24, 2, 13, 17), (25, 13, 22, 1, 25, 2, 0, 2), (26, 13, 22, 1, 26, 2, 13, 19)] && chkV2A (mkR1M 13 22 9) (r1V2ValM 1) [(0, 13, 22, 0, 9, 2, 24, 0), (1, 13, 22, 1, 9, 2, 10, 0), (2, 13, 22, 2, 9, 2, 19, 0), (3, 13, 22, 3, 9, 2, 10, 16), (5, 13, 22, 5, 9, 2, 2, 0), (6, 13, 22, 6, 9, 2, 19, 16), (7, 13, 22, 7, 9, 2, 2, 16), (8, 13, 22, 8, 9, 2, 14, 0), (11, 13, 22, 9, 11, 2, 7, 0), (13, 22, 0, 9, 0, 1, 3, 0), (15, 13, 22, 9, 15, 2, 7, 16), (17, 13, 22, 9, 17, 2, 1, 1), (18, 13, 22, 9, 18, 2, 25, 0), (19, 13, 22, 9, 19, 2, 11, 0), (20, 13, 22, 9, 20, 2, 20, 1), (21, 13, 22, 9, 21, 2, 11, 16), (22, 13, 0, 9, 0, 1, 0, 32), (23, 13, 22, 9, 23, 2, 4, 18), (24, 13, 22, 9, 24, 2, 20, 17), (25, 13, 22, 9, 25, 2, 4, 2), (26, 13, 22, 9, 26, 2, 15, 3)] && chkV2A (mkR1M 13 22 19) (r1V2ValM 2) [(0, 13, 22, 0, 19, 2, 21, 0), (1, 13, 22, 1, 19, 2, 6, 0), (2, 13, 22, 2, 19, 2, 21, 1), (3, 13, 22, 3, 19, 2, 3, 0), (5, 13, 22, 5, 19, 2, 3, 1), (6, 13, 22, 6, 19, 2, 16, 0), (7, 13, 22, 7, 19, 2, 0, 0), (8, 13, 22, 8, 19, 2, 16, 1), (9, 13, 22, 9, 19, 2, 11, 0), (11, 13, 22, 11, 19, 2, 11, 1), (13, 22, 0, 19, 0, 1, 4, 0), (15, 13, 22, 15, 19, 2, 4, 0), (17, 13, 22, 17, 19, 2, 4, 1), (18, 13, 22, 18, 19, 2, 26, 0), (20, 13, 22, 19, 20, 2, 26, 1), (21, 13, 22, 19, 21, 2, 12, 0), (22, 13, 0, 19, 0, 1, 0, 4), (23, 13, 22, 19, 23, 2, 12, 1), (24, 13, 22, 19, 24, 2, 22, 16), (25, 13, 22, 19, 25, 2, 8, 20), (26, 13, 22, 19, 26, 2, 22, 18)] && chkV2A (mkR1M 13 22 0) (r1V2ValM 3) [(1, 13, 22, 0, 1, 2, 23, 0), (2, 13, 22, 0, 2, 2, 31, 0), (3, 13, 22, 0, 3, 2, 23, 16), (5, 13, 22, 0, 5, 2, 17, 1), (6, 13, 22, 0, 6, 2, 31, 16), (7, 13, 22, 0, 7, 2, 17, 17), (8, 13, 22, 0, 8, 2, 28, 1), (9, 13, 22, 0, 9, 2, 24, 0), (11, 13, 22, 0, 11, 2, 19, 1), (13, 22, 0, 0, 0, 1, 5, 0), (15, 13, 22, 0, 15, 2, 19, 17), (17, 13, 22, 0, 17, 2, 14, 3), (18, 13, 22, 0, 18, 2, 32, 0), (19, 13, 22, 0, 19, 2, 21, 0), (20, 13, 22, 0, 20, 2, 29, 1), (21, 13, 22, 0, 21, 2, 21, 16), (22, 13, 0, 0, 0, 1, 1, 0), (23, 13, 22, 0, 23, 2, 16, 18), (24, 13, 22, 0, 24, 2, 29, 17), (25, 13, 22, 0, 25, 2, 16, 2), (26, 13, 22, 0, 26, 2, 27, 3)] && chkV2A (mkR1M 13 22 18) (r1V2ValM 4) [(0, 13, 22, 0, 18, 2, 32, 0), (1, 13, 22, 1, 18, 2, 18, 0), (2, 13, 22, 2, 18, 2, 29, 0), (3, 13, 22, 3, 18, 2, 18, 16), (5, 13, 22, 5, 18, 2, 13, 0), (6, 13, 22, 6, 18, 2, 29, 16), (7, 13, 22, 7, 18, 2, 13, 16), (8, 13, 22, 8, 18, 2, 27, 0), (9, 13, 22, 9, 18, 2, 25, 0), (11, 13, 22, 11, 18, 2, 20, 0), (13, 22, 0, 18, 0, 1, 6, 0), (15, 13, 22, 15, 18, 2, 20, 16), (17, 13, 22, 17, 18, 2, 15, 0), (19, 13, 22, 18, 19, 2, 26, 0), (20, 13, 22, 18, 20, 2, 33, 0), (21, 13, 22, 18, 21, 2, 26, 16), (22, 13, 0, 18, 0, 1, 1, 4), (23, 13, 22, 18, 23, 2, 22, 1), (24, 13, 22, 18, 24, 2, 33, 16), (25, 13, 22, 18, 25, 2, 22, 17), (26, 13, 22, 18, 26, 2, 30, 5)] && chkV2A (mkR1M 4 22 1) (r1V2ValM 5) [(0, 4, 22, 0, 1, 2, 70, 0), (2, 4, 22, 1, 2, 2, 70, 1), (3, 4, 22, 1, 3, 2, 41, 0), (4, 22, 0, 1, 0, 1, 2, 0), (5, 4, 22, 1, 5, 2, 41, 1), (6, 4, 22, 1, 6, 2, 67, 16), (7, 4, 22, 1, 7, 2, 38, 16), (8, 4, 22, 1, 8, 2, 67, 18), (9, 4, 22, 1, 9, 2, 42, 0), (11, 4, 22, 1, 11, 2, 42, 1), (15, 4, 22, 1, 15, 2, 36, 17), (17, 4, 22, 1, 17, 2, 36, 19), (18, 4, 22, 1, 18, 2, 68, 0), (19, 4, 22, 1, 19, 2, 39, 0), (20, 4, 22, 1, 20, 2, 68, 1), (21, 4, 22, 1, 21, 2, 37, 4), (22, 4, 0, 1, 0, 1, 4, 4), (23, 4, 22, 1, 23, 2, 37, 5), (24, 4, 22, 1, 24, 2, 65, 17), (25, 4, 22, 1, 25, 2, 34, 2), (26, 4, 22, 1, 26, 2, 65, 19)] && chkV2A (mkR1M 4 22 9) (r1V2ValM 6) [(0, 4, 22, 0, 9, 2, 71, 0), (1, 4, 22, 1, 9, 2, 42, 0), (2, 4, 22, 2, 9, 2, 69, 0), (3, 4, 22, 3, 9, 2, 42, 16), (4, 22, 0, 9, 0, 1, 3, 0), (5, 4, 22, 5, 9, 2, 36, 0), (6, 4, 22, 6, 9, 2, 69, 16), (7, 4, 22, 7, 9, 2, 36, 16), (8, 4, 22, 8, 9, 2, 66, 0), (11, 4, 22, 9, 11, 2, 40, 0), (15, 4, 22, 9, 15, 2, 40, 16), (17, 4, 22, 9, 17, 2, 35, 1), (18, 4, 22, 9, 18, 2, 71, 4), (19, 4, 22, 9, 19, 2, 42, 4), (20, 4, 22, 9, 20, 2, 69, 4), (21, 4, 22, 9, 21, 2, 42, 20), (22, 4, 0, 9, 0, 1, 3, 4), (23, 4, 22, 9, 23, 2, 36, 4), (24, 4, 22, 9, 24, 2, 69, 20), (25, 4, 22, 9, 25, 2, 36, 20), (26, 4, 22, 9, 26, 2, 66, 4)] && chkV2A (mkR1M 16 22 1) (r1V2ValM 7) [(0, 16, 22, 0, 1, 2, 91, 0), (2, 16, 22, 1, 2, 2, 91, 1), (3, 16, 22, 1, 3, 2, 58, 0), (5, 16, 22, 1, 5, 2, 58, 1), (6, 16, 22, 1, 6, 2, 79, 0), (7, 16, 22, 1, 7, 2, 53, 0), (8, 16, 22, 1, 8, 2, 79, 1), (9, 16, 22, 1, 9, 2, 58, 8), (11, 16, 22, 1, 11, 2, 58, 9), (15, 16, 22, 1, 15, 2, 47, 0), (16, 22, 0, 1, 0, 1, 2, 0), (17, 16, 22, 1, 17, 2, 47, 1), (18, 16, 22, 1, 18, 2, 79, 8), (19, 16, 22, 1, 19, 2, 53, 8), (20, 16, 22, 1, 20, 2, 79, 9), (21, 16, 22, 1, 21, 2, 47, 8), (22, 16, 0, 1, 0, 1, 2, 8), (23, 16, 22, 1, 23, 2, 47, 9), (24, 16, 22, 1, 24, 2, 72, 17), (25, 16, 22, 1, 25, 2, 43, 2), (26, 16, 22, 1, 26, 2, 72, 19)] && chkV2A (mkR1M 16 22 3) (r1V2ValM 8) [(0, 16, 22, 0, 3, 2, 92, 0), (1, 16, 22, 1, 3, 2, 58, 0), (2, 16, 22, 2, 3, 2, 80, 0), (5, 16, 22, 3, 5, 2, 54, 0), (6, 16, 22, 3, 6, 2, 93, 0), (7, 16, 22, 3, 7, 2, 59, 0), (8, 16, 22, 3, 8, 2, 81, 1), (9, 16, 22, 3, 9, 2, 60, 0), (11, 16, 22, 3, 11, 2, 46, 1), (15, 16, 22, 3, 15, 2, 61, 0), (16, 22, 0, 3, 0, 1, 2, 16), (17, 16, 22, 3, 17, 2, 49, 1), (18, 16, 22, 3, 18, 2, 83, 8), (19, 16, 22, 3, 19, 2, 48, 8), (20, 16, 22, 3, 20, 2, 73, 8), (21, 16, 22, 3, 21, 2, 55, 8), (22, 16, 0, 3, 0, 1, 3, 8), (23, 16, 22, 3, 23, 2, 45, 9), (24, 16, 22, 3, 24, 2, 84, 17), (25, 16, 22, 3, 25, 2, 50, 2), (26, 16, 22, 3, 26, 2, 74, 19)] && chkV2A (mkR1M 16 22 7) (r1V2ValM 9) [(0, 16, 22, 0, 7, 2, 82, 0), (1, 16, 22, 1, 7, 2, 53, 0), (2, 16, 22, 2, 7, 2, 82, 1), (3, 16, 22, 3, 7, 2, 59, 0), (5, 16, 22, 5, 7, 2, 59, 1), (6, 16, 22, 6, 7, 2, 94, 0), (8, 16, 22, 7, 8, 2, 94, 1), (9, 16, 22, 7, 9, 2, 48, 0), (11, 16, 22, 7, 11, 2, 48, 1), (15, 16, 22, 7, 15, 2, 62, 0), (16, 22, 0, 7, 0, 1, 2, 2), (17, 16, 22, 7, 17, 2, 62, 1), (18, 16, 22, 7, 18, 2, 75, 0), (19, 16, 22, 7, 19, 2, 44, 0), (20, 16, 22, 7, 20, 2, 75, 1), (21, 16, 22, 7, 21, 2, 51, 8), (22, 16, 0, 7, 0, 1, 4, 8), (23, 16, 22, 7, 23, 2, 51, 9), (24, 16, 22, 7, 24, 2, 85, 17), (25, 16, 22, 7, 25, 2, 56, 2), (26, 16, 22, 7, 26, 2, 85, 19)] && chkV2A (mkR1M 16 22 15) (r1V2ValM 10) [(0, 16, 22, 0, 15, 2, 86, 0), (1, 16, 22, 1, 15, 2, 47, 0), (2, 16, 22, 2, 15, 2, 76, 0), (3, 16, 22, 3, 15, 2, 61, 0), (5, 16, 22, 5, 15, 2, 49, 0), (6, 16, 22, 6, 15, 2, 95, 0), (7, 16, 22, 7, 15, 2, 62, 0), (8, 16, 22, 8, 15, 2, 87, 0), (9, 16, 22, 9, 15, 2, 55, 0), (11, 16, 22, 11, 15, 2, 45, 0), (16, 22, 0, 15, 0, 1, 3, 2), (17, 16, 22, 15, 17, 2, 57, 2), (18, 16, 22, 15, 18, 2, 88, 0), (19, 16, 22, 15, 19, 2, 51, 0), (20, 16, 22, 15, 20, 2, 77, 1), (21, 16, 22, 15, 21, 2, 63, 16), (22, 16, 0, 15, 0, 1, 4, 32), (23, 16, 22, 15, 23, 2, 52, 19), (24, 16, 22, 15, 24, 2, 96, 17), (25, 16, 22, 15, 25, 2, 64, 2), (26, 16, 22, 15, 26, 2, 89, 3)] && chkV2A (mkR1M 10 22 19) (r1V2ValM 11) [(0, 10, 22, 0, 19, 2, 90, 0), (1, 10, 22, 1, 19, 2, 56, 0), (2, 10, 22, 2, 19, 2, 90, 1), (3, 10, 22, 3, 19, 2, 50, 0), (5, 10, 22, 5, 19, 2, 50, 1), (6, 10, 22, 6, 19, 2, 78, 0), (7, 10, 22, 7, 19, 2, 43, 0), (8, 10, 22, 8, 19, 2, 78, 1), (9, 10, 22, 9, 19, 2, 64, 0), (10, 22, 0, 19, 0, 1, 4, 0), (11, 10, 22, 11, 19, 2, 64, 1), (15, 10, 22, 15, 19, 2, 50, 14), (17, 10, 22, 17, 19, 2, 50, 15), (18, 10, 22, 18, 19, 2, 97, 0), (20, 10, 22, 19, 20, 2, 97, 1), (21, 10, 22, 19, 21, 2, 64, 14), (22, 10, 0, 19, 0, 1, 4, 14), (23, 10, 22, 19, 23, 2, 64, 15), (24, 10, 22, 19, 24, 2, 90, 14), (25, 10, 22, 19, 25, 2, 56, 14), (26, 10, 22, 19, 26, 2, 90, 15)] && chkV2A (mkR1M 4 22 0) (r1V2ValM 12) [(1, 4, 22, 0, 1, 2, 70, 0), (2, 4, 22, 0, 2, 2, 101, 0), (3, 4, 22, 0, 3, 2, 70, 16), (4, 22, 0, 0, 0, 1, 5, 0), (5, 4, 22, 0, 5, 2, 67, 1), (6, 4, 22, 0, 6, 2, 101, 16), (7, 4, 22, 0, 7, 2, 67, 17), (8, 4, 22, 0, 8, 2, 99, 1), (9, 4, 22, 0, 9, 2, 71, 0), (11, 4, 22, 0, 11, 2, 69, 1), (15, 4, 22, 0, 15, 2, 69, 17), (17, 4, 22, 0, 17, 2, 66, 3), (18, 4, 22, 0, 18, 2, 102, 0), (19, 4, 22, 0, 19, 2, 68, 4), (20, 4, 22, 0, 20, 2, 100, 1), (21, 4, 22, 0, 21, 2, 68, 20), (22, 4, 0, 0, 0, 1, 6, 4), (23, 4, 22, 0, 23, 2, 65, 4), (24, 4, 22, 0, 24, 2, 100, 17), (25, 4, 22, 0, 25, 2, 65, 20), (26, 4, 22, 0, 26, 2, 98, 3)] && chkV2A (mkR1M 16 22 0) (r1V2ValM 13) [(1, 16, 22, 0, 1, 2, 91, 0), (2, 16, 22, 0, 2, 2, 109, 0), (3, 16, 22, 0, 3, 2, 92, 0), (5, 16, 22, 0, 5, 2, 80, 1), (6, 16, 22, 0, 6, 2, 110, 0), (7, 16, 22, 0, 7, 2, 82, 0), (8, 16, 22, 0, 8, 2, 105, 1), (9, 16, 22, 0, 9, 2, 92, 8), (11, 16, 22, 0, 11, 2, 80, 9), (15, 16, 22, 0, 15, 2, 86, 0), (16, 22, 0, 0, 0, 1, 5, 0), (17, 16, 22, 0, 17, 2, 76, 1), (18, 16, 22, 0, 18, 2, 110, 8), (19, 16, 22, 0, 19, 2, 82, 8), (20, 16, 22, 0, 20, 2, 105, 9), (21, 16, 22, 0, 21, 2, 86, 8), (22, 16, 0, 0, 0, 1, 5, 8), (23, 16, 22, 0, 23, 2, 76, 9), (24, 16, 22, 0, 24, 2, 106, 17), (25, 16, 22, 0, 25, 2, 78, 2), (26, 16, 22, 0, 26, 2, 103, 19)] && chkV2A (mkR1M 16 22 6) (r1V2ValM 14) [(0, 16, 22, 0, 6, 2, 110, 0), (1, 16, 22, 1, 6, 2, 79, 0), (2, 16, 22, 2, 6, 2, 105, 0), (3, 16, 22, 3, 6, 2, 93, 0), (5, 16, 22, 5, 6, 2, 81, 0), (7, 16, 22, 6, 7, 2, 94, 0), (8, 16, 22, 6, 8, 2, 111, 0), (9, 16, 22, 6, 9, 2, 83, 0), (11, 16, 22, 6, 11, 2, 73, 1), (15, 16, 22, 6, 15, 2, 95, 0), (16, 22, 0, 6, 0, 1, 5, 2), (17, 16, 22, 6, 17, 2, 87, 1), (18, 16, 22, 6, 18, 2, 107, 0), (19, 16, 22, 6, 19, 2, 75, 8), (20, 16, 22, 6, 20, 2, 104, 1), (21, 16, 22, 6, 21, 2, 88, 8), (22, 16, 0, 6, 0, 1, 6, 8), (23, 16, 22, 6, 23, 2, 77, 8), (24, 16, 22, 6, 24, 2, 112, 17), (25, 16, 22, 6, 25, 2, 90, 2), (26, 16, 22, 6, 26, 2, 108, 19)] && chkV2A (mkR1M 12 22 18) (r1V2ValM 15) [(0, 12, 22, 0, 18, 2, 112, 0), (1, 12, 22, 1, 18, 2, 84, 0), (2, 12, 22, 2, 18, 2, 106, 0), (3, 12, 22, 3, 18, 2, 85, 0), (5, 12, 22, 5, 18, 2, 72, 0), (6, 12, 22, 6, 18, 2, 108, 0), (7, 12, 22, 7, 18, 2, 74, 0), (8, 12, 22, 8, 18, 2, 103, 0), (9, 12, 22, 9, 18, 2, 96, 0), (11, 12, 22, 11, 18, 2, 84, 45), (12, 22, 0, 18, 0, 1, 6, 0), (15, 12, 22, 15, 18, 2, 89, 16), (17, 12, 22, 17, 18, 2, 74, 45), (19, 12, 22, 18, 19, 2, 96, 45), (20, 12, 22, 18, 20, 2, 112, 45), (21, 12, 22, 18, 21, 2, 97, 16), (22, 12, 0, 18, 0, 1, 6, 30), (23, 12, 22, 18, 23, 2, 85, 45), (24, 12, 22, 18, 24, 2, 113, 16), (25, 12, 22, 18, 25, 2, 89, 30), (26, 12, 22, 18, 26, 2, 108, 45)]
def checkT2V2 : Bool := chkV2B (mkT2M 13 11 15) (t2V2ValM 0) [(4, 4, 13, 11, 15, 2, 1, 4), (10, 10, 13, 11, 15, 2, 0, 38), (12, 12, 13, 11, 15, 2, 0, 46), (14, 13, 14, 11, 15, 2, 0, 40), (16, 13, 16, 11, 15, 2, 0, 32), (22, 13, 22, 11, 15, 2, 1, 0)] && chkV2B (mkT2M 13 5 9) (t2V2ValM 1) [(4, 4, 13, 5, 9, 2, 4, 22), (10, 10, 13, 5, 9, 2, 4, 36), (12, 12, 13, 5, 9, 2, 3, 44), (14, 13, 14, 5, 9, 2, 3, 24), (16, 13, 16, 5, 9, 2, 2, 9), (22, 13, 22, 5, 9, 2, 2, 0)] && chkV2B (mkT2M 13 3 5) (t2V2ValM 2) [(4, 4, 13, 3, 5, 2, 8, 0), (10, 10, 13, 3, 5, 2, 7, 12), (12, 12, 13, 3, 5, 2, 6, 28), (14, 13, 14, 3, 5, 2, 6, 24), (16, 13, 16, 3, 5, 2, 7, 8), (22, 13, 22, 3, 5, 2, 5, 0)] && chkV2B (mkT2M 13 1 3) (t2V2ValM 3) [(4, 4, 13, 1, 3, 2, 12, 4), (10, 10, 13, 1, 3, 2, 11, 12), (12, 12, 13, 1, 3, 2, 11, 28), (14, 13, 14, 1, 3, 2, 10, 24), (16, 13, 16, 1, 3, 2, 10, 8), (22, 13, 22, 1, 3, 2, 9, 0)] && chkV2B (mkT2M 13 8 9) (t2V2ValM 4) [(4, 4, 13, 8, 9, 2, 15, 7), (10, 10, 13, 8, 9, 2, 16, 36), (12, 12, 13, 8, 9, 2, 16, 44), (14, 13, 14, 8, 9, 2, 13, 25), (16, 13, 16, 8, 9, 2, 13, 9), (22, 13, 22, 8, 9, 2, 14, 0)] && chkV2B (mkT2M 13 2 3) (t2V2ValM 5) [(4, 4, 13, 2, 3, 2, 22, 4), (10, 10, 13, 2, 3, 2, 20, 13), (12, 12, 13, 2, 3, 2, 21, 28), (14, 13, 14, 2, 3, 2, 18, 24), (16, 13, 16, 2, 3, 2, 19, 8), (22, 13, 22, 2, 3, 2, 17, 0)] && chkV2B (mkT2M 13 0 1) (t2V2ValM 6) [(4, 4, 13, 0, 1, 2, 26, 4), (10, 10, 13, 0, 1, 2, 26, 12), (12, 12, 13, 0, 1, 2, 25, 28), (14, 13, 14, 0, 1, 2, 24, 24), (16, 13, 16, 0, 1, 2, 23, 8), (22, 13, 22, 0, 1, 2, 23, 0)] && chkV2B (mkT2M 13 8 18) (t2V2ValM 7) [(4, 4, 13, 8, 18, 2, 27, 7), (10, 10, 13, 8, 18, 2, 27, 14), (12, 12, 13, 8, 18, 2, 27, 30), (14, 13, 14, 8, 18, 2, 27, 25), (16, 13, 16, 8, 18, 2, 27, 9), (22, 13, 22, 8, 18, 2, 27, 0)] && chkV2B (mkT2M 13 2 6) (t2V2ValM 8) [(4, 4, 13, 2, 6, 2, 30, 0), (10, 10, 13, 2, 6, 2, 29, 13), (12, 12, 13, 2, 6, 2, 29, 29), (14, 13, 14, 2, 6, 2, 29, 24), (16, 13, 16, 2, 6, 2, 29, 8), (22, 13, 22, 2, 6, 2, 28, 0)] && chkV2B (mkT2M 13 0 2) (t2V2ValM 9) [(4, 4, 13, 0, 2, 2, 33, 4), (10, 10, 13, 0, 2, 2, 33, 12), (12, 12, 13, 0, 2, 2, 32, 28), (14, 13, 14, 0, 2, 2, 32, 24), (16, 13, 16, 0, 2, 2, 31, 8), (22, 13, 22, 0, 2, 2, 31, 0)] && chkV2B (mkT2M 22 7 19) (t2V2ValM 10) [(4, 4, 22, 7, 19, 2, 34, 0), (10, 10, 22, 7, 19, 2, 43, 0), (12, 12, 22, 7, 19, 2, 45, 28), (13, 13, 22, 7, 19, 2, 0, 0), (14, 14, 22, 7, 19, 2, 45, 24), (16, 16, 22, 7, 19, 2, 44, 0)] && chkV2B (mkT2M 22 11 15) (t2V2ValM 11) [(4, 4, 22, 11, 15, 2, 35, 0), (10, 10, 22, 11, 15, 2, 45, 3), (12, 12, 22, 11, 15, 2, 45, 19), (13, 13, 22, 11, 15, 2, 1, 0), (14, 14, 22, 11, 15, 2, 45, 16), (16, 16, 22, 11, 15, 2, 45, 0)] && chkV2B (mkT2M 22 5 9) (t2V2ValM 12) [(4, 4, 22, 5, 9, 2, 36, 0), (10, 10, 22, 5, 9, 2, 49, 2), (12, 12, 22, 5, 9, 2, 47, 18), (13, 13, 22, 5, 9, 2, 2, 0), (14, 14, 22, 5, 9, 2, 48, 16), (16, 16, 22, 5, 9, 2, 46, 0)] && chkV2B (mkT2M 22 3 19) (t2V2ValM 13) [(4, 4, 22, 3, 19, 2, 37, 0), (10, 10, 22, 3, 19, 2, 50, 0), (12, 12, 22, 3, 19, 2, 51, 28), (13, 13, 22, 3, 19, 2, 3, 0), (14, 14, 22, 3, 19, 2, 47, 24), (16, 16, 22, 3, 19, 2, 48, 8)] && chkV2B (mkT2M 22 15 19) (t2V2ValM 14) [(4, 4, 22, 15, 19, 2, 36, 21), (10, 10, 22, 15, 19, 2, 50, 14), (12, 12, 22, 15, 19, 2, 52, 0), (13, 13, 22, 15, 19, 2, 4, 0), (14, 14, 22, 15, 19, 2, 49, 24), (16, 16, 22, 15, 19, 2, 51, 0)] && chkV2B (mkT2M 22 3 5) (t2V2ValM 15) [(4, 4, 22, 3, 5, 2, 38, 0), (10, 10, 22, 3, 5, 2, 54, 2), (12, 12, 22, 3, 5, 2, 53, 18), (13, 13, 22, 3, 5, 2, 5, 0), (14, 14, 22, 3, 5, 2, 53, 16), (16, 16, 22, 3, 5, 2, 54, 0)] && chkV2B (mkT2M 22 1 19) (t2V2ValM 16) [(4, 4, 22, 1, 19, 2, 39, 0), (10, 10, 22, 1, 19, 2, 56, 0), (12, 12, 22, 1, 19, 2, 55, 28), (13, 13, 22, 1, 19, 2, 6, 0), (14, 14, 22, 1, 19, 2, 55, 24), (16, 16, 22, 1, 19, 2, 53, 8)] && chkV2B (mkT2M 22 9 11) (t2V2ValM 17) [(4, 4, 22, 9, 11, 2, 40, 0), (10, 10, 22, 9, 11, 2, 57, 0), (12, 12, 22, 9, 11, 2, 55, 18), (13, 13, 22, 9, 11, 2, 7, 0), (14, 14, 22, 9, 11, 2, 55, 16), (16, 16, 22, 9, 11, 2, 54, 8)] && chkV2B (mkT2M 4 3 5) (t2V2ValM 18) [(10, 4, 10, 3, 5, 2, 57, 12), (12, 4, 12, 3, 5, 2, 56, 28), (13, 4, 13, 3, 5, 2, 8, 0), (14, 4, 14, 3, 5, 2, 56, 24), (16, 4, 16, 3, 5, 2, 57, 8), (22, 4, 22, 3, 5, 2, 38, 0)] && chkV2B (mkT2M 22 1 3) (t2V2ValM 19) [(4, 4, 22, 1, 3, 2, 41, 0), (10, 10, 22, 1, 3, 2, 59, 2), (12, 12, 22, 1, 3, 2, 59, 18), (13, 13, 22, 1, 3, 2, 9, 0), (14, 14, 22, 1, 3, 2, 58, 16), (16, 16, 22, 1, 3, 2, 58, 0)] && chkV2B (mkT2M 22 1 9) (t2V2ValM 20) [(4, 4, 22, 1, 9, 2, 42, 0), (10, 10, 22, 1, 9, 2, 62, 2), (12, 12, 22, 1, 9, 2, 61, 18), (13, 13, 22, 1, 9, 2, 10, 0), (14, 14, 22, 1, 9, 2, 60, 16), (16, 16, 22, 1, 9, 2, 58, 8)] && chkV2B (mkT2M 22 9 19) (t2V2ValM 21) [(4, 4, 22, 9, 19, 2, 42, 4), (10, 10, 22, 9, 19, 2, 64, 0), (12, 12, 22, 9, 19, 2, 63, 1), (13, 13, 22, 9, 19, 2, 11, 0), (14, 14, 22, 9, 19, 2, 61, 24), (16, 16, 22, 9, 19, 2, 59, 8)] && chkV2B (mkT2M 22 19 21) (t2V2ValM 22) [(4, 4, 22, 19, 21, 2, 41, 4), (10, 10, 22, 19, 21, 2, 64, 14), (12, 12, 22, 19, 21, 2, 64, 30), (13, 13, 22, 19, 21, 2, 12, 0), (14, 14, 22, 19, 21, 2, 62, 24), (16, 16, 22, 19, 21, 2, 62, 8)] && chkV2B (mkT2M 22 5 18) (t2V2ValM 23) [(4, 4, 22, 5, 18, 2, 65, 0), (10, 10, 22, 5, 18, 2, 74, 16), (12, 12, 22, 5, 18, 2, 72, 0), (13, 13, 22, 5, 18, 2, 13, 0), (14, 14, 22, 5, 18, 2, 75, 16), (16, 16, 22, 5, 18, 2, 73, 9)] && chkV2B (mkT2M 22 8 9) (t2V2ValM 24) [(4, 4, 22, 8, 9, 2, 66, 0), (10, 10, 22, 8, 9, 2, 76, 2), (12, 12, 22, 8, 9, 2, 76, 18), (13, 13, 22, 8, 9, 2, 14, 0), (14, 14, 22, 8, 9, 2, 73, 16), (16, 16, 22, 8, 9, 2, 73, 0)] && chkV2B (mkT2M 22 17 18) (t2V2ValM 25) [(4, 4, 22, 17, 18, 2, 66, 7), (10, 10, 22, 17, 18, 2, 74, 37), (12, 12, 22, 17, 18, 2, 74, 45), (13, 13, 22, 17, 18, 2, 15, 0), (14, 14, 22, 17, 18, 2, 77, 16), (16, 16, 22, 17, 18, 2, 77, 0)] && chkV2B (mkT2M 22 6 19) (t2V2ValM 26) [(4, 4, 22, 6, 19, 2, 65, 21), (10, 10, 22, 6, 19, 2, 78, 0), (12, 12, 22, 6, 19, 2, 77, 29), (13, 13, 22, 6, 19, 2, 16, 0), (14, 14, 22, 6, 19, 2, 76, 24), (16, 16, 22, 6, 19, 2, 75, 8)] && chkV2B (mkT2M 22 2 3) (t2V2ValM 27) [(4, 4, 22, 2, 3, 2, 67, 0), (10, 10, 22, 2, 3, 2, 81, 3), (12, 12, 22, 2, 3, 2, 82, 18), (13, 13, 22, 2, 3, 2, 17, 0), (14, 14, 22, 2, 3, 2, 79, 16), (16, 16, 22, 2, 3, 2, 80, 0)] && chkV2B (mkT2M 22 1 18) (t2V2ValM 28) [(4, 4, 22, 1, 18, 2, 68, 0), (10, 10, 22, 1, 18, 2, 85, 16), (12, 12, 22, 1, 18, 2, 84, 0), (13, 13, 22, 1, 18, 2, 18, 0), (14, 14, 22, 1, 18, 2, 83, 24), (16, 16, 22, 1, 18, 2, 79, 8)] && chkV2B (mkT2M 22 2 9) (t2V2ValM 29) [(4, 4, 22, 2, 9, 2, 69, 0), (10, 10, 22, 2, 9, 2, 87, 2), (12, 12, 22, 2, 9, 2, 86, 18), (13, 13, 22, 2, 9, 2, 19, 0), (14, 14, 22, 2, 9, 2, 83, 16), (16, 16, 22, 2, 9, 2, 80, 8)] && chkV2B (mkT2M 22 11 18) (t2V2ValM 30) [(4, 4, 22, 11, 18, 2, 69, 5), (10, 10, 22, 11, 18, 2, 89, 0), (12, 12, 22, 11, 18, 2, 84, 45), (13, 13, 22, 11, 18, 2, 20, 0), (14, 14, 22, 11, 18, 2, 88, 16), (16, 16, 22, 11, 18, 2, 81, 8)] && chkV2B (mkT2M 22 0 19) (t2V2ValM 31) [(4, 4, 22, 0, 19, 2, 68, 4), (10, 10, 22, 0, 19, 2, 90, 0), (12, 12, 22, 0, 19, 2, 88, 28), (13, 13, 22, 0, 19, 2, 21, 0), (14, 14, 22, 0, 19, 2, 86, 24), (16, 16, 22, 0, 19, 2, 82, 8)] && chkV2B (mkT2M 22 20 21) (t2V2ValM 32) [(4, 4, 22, 20, 21, 2, 67, 4), (10, 10, 22, 20, 21, 2, 89, 15), (12, 12, 22, 20, 21, 2, 90, 30), (13, 13, 22, 20, 21, 2, 22, 0), (14, 14, 22, 20, 21, 2, 85, 41), (16, 16, 22, 20, 21, 2, 87, 8)] && chkV2B (mkT2M 22 0 1) (t2V2ValM 33) [(4, 4, 22, 0, 1, 2, 70, 0), (10, 10, 22, 0, 1, 2, 94, 2), (12, 12, 22, 0, 1, 2, 93, 18), (13, 13, 22, 0, 1, 2, 23, 0), (14, 14, 22, 0, 1, 2, 92, 16), (16, 16, 22, 0, 1, 2, 91, 0)] && chkV2B (mkT2M 22 0 9) (t2V2ValM 34) [(4, 4, 22, 0, 9, 2, 71, 0), (10, 10, 22, 0, 9, 2, 95, 2), (12, 12, 22, 0, 9, 2, 95, 18), (13, 13, 22, 0, 9, 2, 24, 0), (14, 14, 22, 0, 9, 2, 92, 24), (16, 16, 22, 0, 9, 2, 92, 8)] && chkV2B (mkT2M 22 9 18) (t2V2ValM 35) [(4, 4, 22, 9, 18, 2, 71, 4), (10, 10, 22, 9, 18, 2, 96, 16), (12, 12, 22, 9, 18, 2, 96, 0), (13, 13, 22, 9, 18, 2, 25, 0), (14, 14, 22, 9, 18, 2, 93, 24), (16, 16, 22, 9, 18, 2, 93, 8)] && chkV2B (mkT2M 22 18 19) (t2V2ValM 36) [(4, 4, 22, 18, 19, 2, 70, 4), (10, 10, 22, 18, 19, 2, 97, 0), (12, 12, 22, 18, 19, 2, 96, 45), (13, 13, 22, 18, 19, 2, 26, 0), (14, 14, 22, 18, 19, 2, 95, 24), (16, 16, 22, 18, 19, 2, 94, 8)] && chkV2B (mkT2M 22 8 18) (t2V2ValM 37) [(4, 4, 22, 8, 18, 2, 98, 0), (10, 10, 22, 8, 18, 2, 103, 16), (12, 12, 22, 8, 18, 2, 103, 0), (13, 13, 22, 8, 18, 2, 27, 0), (14, 14, 22, 8, 18, 2, 104, 16), (16, 16, 22, 8, 18, 2, 104, 0)] && chkV2B (mkT2M 22 2 6) (t2V2ValM 38) [(4, 4, 22, 2, 6, 2, 99, 0), (10, 10, 22, 2, 6, 2, 105, 3), (12, 12, 22, 2, 6, 2, 105, 19), (13, 13, 22, 2, 6, 2, 28, 0), (14, 14, 22, 2, 6, 2, 105, 16), (16, 16, 22, 2, 6, 2, 105, 0)] && chkV2B (mkT2M 22 2 18) (t2V2ValM 39) [(4, 4, 22, 2, 18, 2, 100, 0), (10, 10, 22, 2, 18, 2, 108, 16), (12, 12, 22, 2, 18, 2, 106, 0), (13, 13, 22, 2, 18, 2, 29, 0), (14, 14, 22, 2, 18, 2, 107, 16), (16, 16, 22, 2, 18, 2, 105, 8)] && chkV2B (mkT2M 4 2 6) (t2V2ValM 40) [(10, 4, 10, 2, 6, 2, 108, 38), (12, 4, 12, 2, 6, 2, 108, 46), (13, 4, 13, 2, 6, 2, 30, 0), (14, 4, 14, 2, 6, 2, 108, 40), (16, 4, 16, 2, 6, 2, 108, 32), (22, 4, 22, 2, 6, 2, 99, 0)] && chkV2B (mkT2M 22 0 2) (t2V2ValM 41) [(4, 4, 22, 0, 2, 2, 101, 0), (10, 10, 22, 0, 2, 2, 111, 2), (12, 12, 22, 0, 2, 2, 110, 18), (13, 13, 22, 0, 2, 2, 31, 0), (14, 14, 22, 0, 2, 2, 110, 16), (16, 16, 22, 0, 2, 2, 109, 0)] && chkV2B (mkT2M 22 0 18) (t2V2ValM 42) [(4, 4, 22, 0, 18, 2, 102, 0), (10, 10, 22, 0, 18, 2, 112, 16), (12, 12, 22, 0, 18, 2, 112, 0), (13, 13, 22, 0, 18, 2, 32, 0), (14, 14, 22, 0, 18, 2, 110, 24), (16, 16, 22, 0, 18, 2, 110, 8)] && chkV2B (mkT2M 22 18 20) (t2V2ValM 43) [(4, 4, 22, 18, 20, 2, 101, 4), (10, 10, 22, 18, 20, 2, 113, 0), (12, 12, 22, 18, 20, 2, 112, 45), (13, 13, 22, 18, 20, 2, 33, 0), (14, 14, 22, 18, 20, 2, 112, 41), (16, 16, 22, 18, 20, 2, 111, 8)]
def checkV2Sums : Bool :=
  let n1 := (rangeM 7).foldl (fun a i => a + Int.ofNat (s1SzM i) * v2S1M i * v2S1M i) 0
  let n2 := (rangeM 114).foldl (fun a i => a + Int.ofNat (s2SzM i) * v2S2M i * v2S2M i) 0
  let ke1 := (rangeM 7).foldl (fun a i => let (p, q) := s1GetM i; a + Int.ofNat (s1SzM i * kineticM (mkS1M p q)) * v2S1M i * v2S1M i) 0
  let ke2 := (rangeM 114).foldl (fun a i => let (p1, p2, q1, q2) := s2GetM i; a + Int.ofNat (s2SzM i * kineticM (mkS2M p1 p2 q1 q2)) * v2S2M i * v2S2M i) 0
  let p0 := (rangeM 2).foldl (fun a i => a + Int.ofNat (r0SzM i) * r0V2ValM i * r0V2ValM i) 0
  let p1 := (rangeM 16).foldl (fun a i => a + Int.ofNat (r1SzM i) * r1V2ValM i * r1V2ValM i) 0
  let byv := (rangeM 44).foldl (fun a i => a + Int.ofNat (t2SzM i) * t2V2ValM i * t2V2ValM i) 0
  let N2 := v2S0M * v2S0M + n1 + n2
  let KE := ke1 + ke2
  intBeq N2 25004393 && intBeq KE 20667864 && intBeq n2 109572 && intBeq p0 465380023 && intBeq p1 14066424 && intBeq byv 702624 &&
  intBle (1000 * (22 * KE - 21 * n2 + 3 * (byv - p0 - p1))) ((-1788 : Int) * (22 * N2))
def checkS1N1 : Bool := chkS1N1One 0 [(4, [(74, 4), (39, 12), (29, 30), (13, 4), (29, 26), (19, 10), (18, 0)]), (10, [(39, 4), (74, 12), (29, 46), (13, 12), (29, 42), (18, 8), (19, 2)]), (12, [(38, 5), (38, 13), (70, 28), (12, 28), (28, 24), (17, 34), (17, 18)]), (14, [(38, 4), (38, 12), (28, 28), (12, 24), (70, 24), (17, 32), (17, 16)]), (16, [(37, 4), (36, 12), (27, 44), (11, 8), (27, 40), (65, 8), (16, 0)]), (22, [(36, 4), (37, 12), (27, 28), (11, 0), (27, 24), (16, 8), (65, 0)])] [617, 617, 257, (-11790 : Int), 257, 146, 146] && chkS1N1One 1 [(4, [(83, 4), (58, 36), (58, 44), (15, 4), (49, 26), (49, 10), (48, 0)]), (10, [(58, 20), (83, 12), (58, 28), (15, 12), (49, 42), (48, 8), (49, 2)]), (12, [(58, 4), (58, 12), (83, 28), (15, 28), (48, 24), (49, 34), (49, 18)]), (14, [(57, 20), (57, 36), (56, 28), (14, 24), (79, 24), (47, 32), (47, 16)]), (16, [(57, 4), (56, 12), (57, 44), (14, 8), (47, 40), (79, 8), (47, 0)]), (22, [(56, 4), (57, 12), (57, 28), (14, 0), (47, 24), (47, 8), (79, 0)])] [275, 275, 275, (-11071 : Int), 104, 104, 104] && chkS1N1One 2 [(4, [(75, 4), (40, 12), (30, 28), (0, 0), (30, 24), (20, 8), (66, 0)]), (10, [(45, 4), (76, 12), (33, 29), (4, 2), (33, 25), (23, 8), (69, 2)]), (12, [(43, 5), (44, 13), (72, 28), (3, 18), (32, 24), (22, 9), (68, 18)]), (13, [(36, 4), (37, 12), (27, 28), (11, 0), (27, 24), (16, 8), (65, 0)]), (14, [(43, 4), (44, 12), (32, 28), (3, 16), (72, 24), (22, 8), (68, 16)]), (16, [(42, 4), (42, 12), (31, 28), (2, 0), (31, 24), (67, 8), (67, 0)])] [(-615 : Int), (-543 : Int), (-236 : Int), (-259 : Int), (-236 : Int), (-135 : Int), 10825] && chkS1N1One 3 [(4, [(71, 4), (41, 36), (41, 44), (1, 0), (21, 24), (21, 8), (71, 0)]), (10, [(34, 6), (77, 36), (46, 44), (5, 2), (25, 25), (24, 8), (73, 2)]), (12, [(34, 22), (46, 36), (77, 44), (5, 18), (24, 24), (25, 9), (73, 18)]), (13, [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)]), (14, [(32, 20), (44, 36), (43, 44), (3, 24), (68, 24), (22, 32), (72, 16)]), (16, [(32, 4), (43, 36), (44, 44), (3, 8), (22, 40), (68, 8), (72, 0)])] [268, 625, 625, 282, 134, 134, (-11573 : Int)] && chkS1N1One 4 [(4, [(66, 4), (40, 14), (30, 30), (0, 4), (30, 26), (20, 10), (75, 0)]), (10, [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)]), (12, [(24, 22), (46, 15), (73, 28), (5, 28), (34, 24), (25, 34), (77, 1)]), (13, [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)]), (14, [(24, 20), (46, 14), (34, 28), (5, 24), (73, 24), (25, 32), (77, 0)]), (16, [(23, 4), (45, 14), (33, 44), (4, 8), (33, 40), (69, 8), (76, 0)])] [(-130 : Int), (-835 : Int), (-288 : Int), (-354 : Int), (-288 : Int), (-146 : Int), 13860] && chkS1N1One 5 [(4, [(84, 4), (59, 12), (59, 28), (7, 0), (50, 24), (50, 8), (80, 0)]), (10, [(62, 20), (85, 12), (63, 28), (9, 2), (53, 25), (52, 8), (82, 2)]), (12, [(62, 4), (63, 12), (85, 28), (9, 18), (52, 24), (53, 9), (82, 18)]), (13, [(56, 4), (57, 12), (57, 28), (14, 0), (47, 24), (47, 8), (79, 0)]), (14, [(60, 20), (61, 12), (60, 28), (8, 16), (81, 24), (51, 8), (81, 16)]), (16, [(60, 4), (60, 12), (61, 28), (8, 0), (51, 24), (81, 8), (81, 0)])] [(-281 : Int), (-263 : Int), (-263 : Int), (-171 : Int), (-102 : Int), (-102 : Int), 10569] && chkS1N1One 6 [(4, [(80, 4), (59, 14), (59, 30), (7, 4), (50, 26), (50, 10), (84, 0)]), (10, [(54, 6), (86, 37), (64, 30), (10, 16), (55, 25), (54, 8), (86, 16)]), (12, [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)]), (13, [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)]), (14, [(52, 20), (63, 37), (62, 45), (9, 24), (82, 24), (53, 32), (85, 16)]), (16, [(52, 4), (62, 37), (63, 45), (9, 8), (53, 40), (82, 8), (85, 0)])] [(-83 : Int), (-293 : Int), (-293 : Int), (-186 : Int), (-89 : Int), (-89 : Int), 11668]
def checkS2N2_a : Bool := chkS2N2One 0 13 22 7 19 [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)] [(36, 6), (16, 12), (27, 29), (11, 2), (27, 25), (37, 8), (65, 2)] 13 10 0 22 0 24 && chkS2N2One 1 13 22 11 15 [(28, 6), (17, 12), (38, 46), (12, 2), (17, 25), (38, 32), (70, 2)] [(28, 5), (38, 38), (17, 28), (12, 1), (38, 40), (17, 9), (70, 1)] 13 11 0 22 0 0 && chkS2N2One 2 13 22 5 9 [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)] [(36, 22), (27, 13), (16, 28), (11, 18), (37, 24), (27, 9), (65, 18)] 13 12 0 22 1 0 && chkS2N2One 3 13 22 3 19 [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)] [(36, 20), (27, 12), (37, 28), (11, 16), (16, 24), (27, 8), (65, 16)] 13 13 0 22 1 32 && chkS2N2One 4 13 22 15 19 [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)] [(28, 6), (17, 12), (38, 46), (12, 2), (17, 25), (38, 32), (70, 2)] 13 14 0 22 1 21 && chkS2N2One 5 13 22 3 5 [(36, 22), (27, 13), (16, 28), (11, 18), (37, 24), (27, 9), (65, 18)] [(36, 20), (27, 12), (37, 28), (11, 16), (16, 24), (27, 8), (65, 16)] 13 15 0 22 2 0 && chkS2N2One 6 13 22 1 19 [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)] [(36, 4), (37, 12), (27, 28), (11, 0), (27, 24), (16, 8), (65, 0)] 13 16 0 22 2 32 && chkS2N2One 7 13 22 9 11 [(28, 5), (38, 38), (17, 28), (12, 1), (38, 40), (17, 9), (70, 1)] [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)] 13 17 0 22 2 8 && chkS2N2One 8 4 13 3 5 [(74, 22), (29, 15), (19, 30), (13, 22), (39, 24), (29, 11), (18, 18)] [(74, 20), (29, 14), (39, 28), (13, 20), (19, 26), (29, 10), (18, 16)] 4 2 0 13 18 0 && chkS2N2One 9 13 22 1 3 [(36, 20), (27, 12), (37, 28), (11, 16), (16, 24), (27, 8), (65, 16)] [(36, 4), (37, 12), (27, 28), (11, 0), (27, 24), (16, 8), (65, 0)] 13 19 0 22 3 0 && chkS2N2One 10 13 22 1 9 [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)] [(36, 4), (37, 12), (27, 28), (11, 0), (27, 24), (16, 8), (65, 0)] 13 20 0 22 3 8 && chkS2N2One 11 13 22 9 19 [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)] [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)] 13 21 0 22 3 10 && chkS2N2One 12 13 22 19 21 [(18, 20), (29, 12), (39, 30), (13, 16), (19, 24), (29, 8), (74, 16)] [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)] 13 22 0 22 3 4 && chkS2N2One 13 13 22 5 18 [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] [(36, 22), (27, 13), (16, 28), (11, 18), (37, 24), (27, 9), (65, 18)] 13 23 0 22 4 9 && chkS2N2One 14 13 22 8 9 [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)] [(56, 7), (47, 13), (47, 29), (14, 3), (57, 25), (57, 9), (79, 3)] 13 24 0 22 4 0 && chkS2N2One 15 13 22 17 18 [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] [(28, 7), (17, 13), (17, 29), (12, 3), (38, 42), (38, 34), (70, 3)] 13 25 0 22 4 7 && chkS2N2One 16 13 22 6 19 [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)] [(56, 6), (47, 12), (57, 29), (14, 2), (47, 25), (57, 8), (79, 2)] 13 26 0 22 4 26 && chkS2N2One 17 13 22 2 3 [(36, 20), (27, 12), (37, 28), (11, 16), (16, 24), (27, 8), (65, 16)] [(56, 5), (57, 13), (47, 28), (14, 1), (57, 24), (47, 9), (79, 1)] 13 27 0 22 5 0 && chkS2N2One 18 13 22 1 18 [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] [(36, 4), (37, 12), (27, 28), (11, 0), (27, 24), (16, 8), (65, 0)] 13 28 0 22 5 32 && chkS2N2One 19 13 22 2 9 [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)] [(56, 5), (57, 13), (47, 28), (14, 1), (57, 24), (47, 9), (79, 1)] 13 29 0 22 5 8 && chkS2N2One 20 13 22 11 18 [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] [(28, 5), (38, 38), (17, 28), (12, 1), (38, 40), (17, 9), (70, 1)] 13 30 0 22 5 11 && chkS2N2One 21 13 22 0 19 [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)] [(56, 4), (57, 12), (57, 28), (14, 0), (47, 24), (47, 8), (79, 0)] 13 31 0 22 5 33 && chkS2N2One 22 13 22 20 21 [(18, 20), (29, 12), (39, 30), (13, 16), (19, 24), (29, 8), (74, 16)] [(48, 5), (58, 39), (49, 28), (15, 1), (58, 41), (49, 9), (83, 1)] 13 32 0 22 5 4 && chkS2N2One 23 13 22 0 1 [(36, 4), (37, 12), (27, 28), (11, 0), (27, 24), (16, 8), (65, 0)] [(56, 4), (57, 12), (57, 28), (14, 0), (47, 24), (47, 8), (79, 0)] 13 33 0 22 6 0 && chkS2N2One 24 13 22 0 9 [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)] [(56, 4), (57, 12), (57, 28), (14, 0), (47, 24), (47, 8), (79, 0)] 13 34 0 22 6 32 && chkS2N2One 25 13 22 9 18 [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)] 13 35 0 22 6 33 && chkS2N2One 26 13 22 18 19 [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)] [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] 13 36 0 22 6 4 && chkS2N2One 27 13 22 8 18 [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] [(56, 7), (47, 13), (47, 29), (14, 3), (57, 25), (57, 9), (79, 3)] 13 37 0 22 7 0 && chkS2N2One 28 13 22 2 6 [(56, 6), (47, 12), (57, 29), (14, 2), (47, 25), (57, 8), (79, 2)] [(56, 5), (57, 13), (47, 28), (14, 1), (57, 24), (47, 9), (79, 1)] 13 38 0 22 8 0 && chkS2N2One 29 13 22 2 18 [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] [(56, 5), (57, 13), (47, 28), (14, 1), (57, 24), (47, 9), (79, 1)] 13 39 0 22 8 8 && chkS2N2One 30 4 13 2 6 [(83, 6), (49, 14), (58, 46), (15, 6), (49, 27), (58, 32), (48, 2)] [(83, 5), (58, 38), (49, 30), (15, 5), (58, 40), (49, 11), (48, 1)] 4 8 0 13 40 0 && chkS2N2One 31 13 22 0 2 [(56, 5), (57, 13), (47, 28), (14, 1), (57, 24), (47, 9), (79, 1)] [(56, 4), (57, 12), (57, 28), (14, 0), (47, 24), (47, 8), (79, 0)] 13 41 0 22 9 0 && chkS2N2One 32 13 22 0 18 [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] [(56, 4), (57, 12), (57, 28), (14, 0), (47, 24), (47, 8), (79, 0)] 13 42 0 22 9 32 && chkS2N2One 33 13 22 18 20 [(48, 5), (58, 39), (49, 28), (15, 1), (58, 41), (49, 9), (83, 1)] [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] 13 43 0 22 9 4 && chkS2N2One 34 4 22 7 19 [(66, 4), (40, 14), (30, 30), (0, 4), (30, 26), (20, 10), (75, 0)] [(75, 6), (20, 12), (30, 29), (0, 2), (30, 25), (40, 8), (66, 2)] 4 10 0 22 10 6 && chkS2N2One 35 4 22 11 15 [(71, 6), (21, 12), (41, 46), (1, 2), (21, 25), (41, 32), (71, 2)] [(71, 5), (41, 38), (21, 28), (1, 1), (41, 40), (21, 9), (71, 1)] 4 11 0 22 11 4 && chkS2N2One 36 4 22 5 9 [(71, 4), (41, 36), (41, 44), (1, 0), (21, 24), (21, 8), (71, 0)] [(75, 22), (30, 13), (20, 28), (0, 18), (40, 24), (30, 9), (66, 18)] 4 12 0 22 14 22 && chkS2N2One 37 4 22 3 19 [(66, 4), (40, 14), (30, 30), (0, 4), (30, 26), (20, 10), (75, 0)] [(75, 20), (30, 12), (40, 28), (0, 16), (20, 24), (30, 8), (66, 16)] 4 13 0 22 13 20
def checkS2N2_b : Bool := chkS2N2One 38 4 22 3 5 [(75, 22), (30, 13), (20, 28), (0, 18), (40, 24), (30, 9), (66, 18)] [(75, 20), (30, 12), (40, 28), (0, 16), (20, 24), (30, 8), (66, 16)] 4 15 0 22 18 0 && chkS2N2One 39 4 22 1 19 [(66, 4), (40, 14), (30, 30), (0, 4), (30, 26), (20, 10), (75, 0)] [(75, 4), (40, 12), (30, 28), (0, 0), (30, 24), (20, 8), (66, 0)] 4 16 0 22 16 4 && chkS2N2One 40 4 22 9 11 [(71, 5), (41, 38), (21, 28), (1, 1), (41, 40), (21, 9), (71, 1)] [(71, 4), (41, 36), (41, 44), (1, 0), (21, 24), (21, 8), (71, 0)] 4 17 0 22 17 4 && chkS2N2One 41 4 22 1 3 [(75, 20), (30, 12), (40, 28), (0, 16), (20, 24), (30, 8), (66, 16)] [(75, 4), (40, 12), (30, 28), (0, 0), (30, 24), (20, 8), (66, 0)] 4 19 0 22 22 4 && chkS2N2One 42 4 22 1 9 [(71, 4), (41, 36), (41, 44), (1, 0), (21, 24), (21, 8), (71, 0)] [(75, 4), (40, 12), (30, 28), (0, 0), (30, 24), (20, 8), (66, 0)] 4 20 0 22 21 4 && chkS2N2One 43 10 22 7 19 [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)] [(42, 6), (67, 12), (31, 29), (2, 2), (31, 25), (42, 8), (67, 2)] 10 10 0 22 10 14 && chkS2N2One 44 16 22 7 19 [(23, 4), (45, 14), (33, 44), (4, 8), (33, 40), (69, 8), (76, 0)] [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)] 16 10 0 22 10 8 && chkS2N2One 45 16 22 11 15 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(32, 5), (43, 38), (22, 44), (3, 9), (44, 40), (68, 9), (72, 1)] 16 11 0 22 10 32 && chkS2N2One 46 16 22 5 9 [(32, 4), (43, 36), (44, 44), (3, 8), (22, 40), (68, 8), (72, 0)] [(43, 22), (32, 13), (22, 28), (3, 1), (44, 24), (72, 9), (68, 1)] 16 12 0 22 12 9 && chkS2N2One 47 16 22 1 15 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(42, 4), (42, 12), (31, 28), (2, 0), (31, 24), (67, 8), (67, 0)] 16 12 17 22 13 32 && chkS2N2One 48 16 22 7 9 [(32, 4), (43, 36), (44, 44), (3, 8), (22, 40), (68, 8), (72, 0)] [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)] 16 12 16 22 13 8 && chkS2N2One 49 16 22 5 15 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(43, 22), (32, 13), (22, 28), (3, 1), (44, 24), (72, 9), (68, 1)] 16 12 2 22 14 32 && chkS2N2One 50 10 22 3 19 [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)] [(43, 21), (72, 12), (44, 29), (3, 2), (22, 25), (32, 8), (68, 2)] 10 13 0 22 14 14 && chkS2N2One 51 16 22 15 19 [(23, 4), (45, 14), (33, 44), (4, 8), (33, 40), (69, 8), (76, 0)] [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] 16 14 0 22 13 33 && chkS2N2One 52 12 22 15 19 [(24, 22), (46, 15), (73, 28), (5, 28), (34, 24), (25, 34), (77, 1)] [(34, 23), (25, 13), (77, 46), (5, 19), (24, 25), (46, 32), (73, 19)] 12 14 0 22 14 47 && chkS2N2One 53 16 22 1 7 [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)] [(42, 4), (42, 12), (31, 28), (2, 0), (31, 24), (67, 8), (67, 0)] 16 15 16 22 16 8 && chkS2N2One 54 16 22 3 5 [(43, 22), (32, 13), (22, 28), (3, 1), (44, 24), (72, 9), (68, 1)] [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)] 16 15 0 22 17 8 && chkS2N2One 55 16 22 9 15 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(32, 4), (43, 36), (44, 44), (3, 8), (22, 40), (68, 8), (72, 0)] 16 17 16 22 16 32 && chkS2N2One 56 10 22 1 19 [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)] [(45, 4), (76, 12), (33, 29), (4, 2), (33, 25), (23, 8), (69, 2)] 10 16 0 22 18 32 && chkS2N2One 57 10 22 9 11 [(34, 7), (77, 38), (25, 29), (5, 3), (46, 40), (24, 9), (73, 3)] [(34, 6), (77, 36), (46, 44), (5, 2), (25, 25), (24, 8), (73, 2)] 10 17 0 22 18 8 && chkS2N2One 58 16 22 1 3 [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)] [(42, 4), (42, 12), (31, 28), (2, 0), (31, 24), (67, 8), (67, 0)] 16 19 0 22 20 8 && chkS2N2One 59 16 22 3 7 [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)] [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)] 16 19 2 22 21 8 && chkS2N2One 60 16 22 3 9 [(32, 4), (43, 36), (44, 44), (3, 8), (22, 40), (68, 8), (72, 0)] [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)] 16 20 16 22 20 32 && chkS2N2One 61 16 22 3 15 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)] 16 20 17 22 21 32 && chkS2N2One 62 16 22 7 15 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)] 16 20 2 22 22 8 && chkS2N2One 63 14 22 11 19 [(24, 20), (46, 14), (34, 28), (5, 24), (73, 24), (25, 32), (77, 0)] [(34, 20), (46, 38), (24, 28), (5, 16), (77, 40), (25, 8), (73, 16)] 14 21 1 22 21 41 && chkS2N2One 64 10 22 9 19 [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)] [(34, 6), (77, 36), (46, 44), (5, 2), (25, 25), (24, 8), (73, 2)] 10 21 0 22 22 14 && chkS2N2One 65 4 22 5 18 [(80, 4), (59, 14), (59, 30), (7, 4), (50, 26), (50, 10), (84, 0)] [(75, 22), (30, 13), (20, 28), (0, 18), (40, 24), (30, 9), (66, 18)] 4 23 0 22 26 22 && chkS2N2One 66 4 22 8 9 [(71, 4), (41, 36), (41, 44), (1, 0), (21, 24), (21, 8), (71, 0)] [(84, 7), (50, 13), (50, 29), (7, 3), (59, 25), (59, 9), (80, 3)] 4 24 0 22 25 7 && chkS2N2One 67 4 22 2 3 [(75, 20), (30, 12), (40, 28), (0, 16), (20, 24), (30, 8), (66, 16)] [(84, 5), (59, 13), (50, 28), (7, 1), (59, 24), (50, 9), (80, 1)] 4 27 0 22 32 4 && chkS2N2One 68 4 22 1 18 [(80, 4), (59, 14), (59, 30), (7, 4), (50, 26), (50, 10), (84, 0)] [(75, 4), (40, 12), (30, 28), (0, 0), (30, 24), (20, 8), (66, 0)] 4 28 0 22 31 4 && chkS2N2One 69 4 22 2 9 [(71, 4), (41, 36), (41, 44), (1, 0), (21, 24), (21, 8), (71, 0)] [(84, 5), (59, 13), (50, 28), (7, 1), (59, 24), (50, 9), (80, 1)] 4 29 0 22 30 5 && chkS2N2One 70 4 22 0 1 [(75, 4), (40, 12), (30, 28), (0, 0), (30, 24), (20, 8), (66, 0)] [(84, 4), (59, 12), (59, 28), (7, 0), (50, 24), (50, 8), (80, 0)] 4 33 0 22 36 4 && chkS2N2One 71 4 22 0 9 [(71, 4), (41, 36), (41, 44), (1, 0), (21, 24), (21, 8), (71, 0)] [(84, 4), (59, 12), (59, 28), (7, 0), (50, 24), (50, 8), (80, 0)] 4 34 0 22 35 4 && chkS2N2One 72 12 22 5 18 [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)] [(42, 22), (31, 13), (67, 28), (2, 18), (42, 24), (31, 9), (67, 18)] 12 23 0 22 23 45 && chkS2N2One 73 16 22 8 9 [(32, 4), (43, 36), (44, 44), (3, 8), (22, 40), (68, 8), (72, 0)] [(62, 23), (52, 13), (53, 28), (9, 1), (63, 25), (85, 9), (82, 1)] 16 24 0 22 23 9 && chkS2N2One 74 12 22 7 18 [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)] [(43, 7), (22, 13), (72, 29), (3, 19), (32, 25), (44, 9), (68, 19)] 12 23 16 22 25 30 && chkS2N2One 75 16 22 7 18 [(52, 4), (62, 37), (63, 45), (9, 8), (53, 40), (82, 8), (85, 0)] [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)] 16 23 16 22 26 8
def checkS2N2_c : Bool := chkS2N2One 76 16 22 2 15 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(60, 5), (60, 13), (51, 28), (8, 1), (61, 24), (81, 9), (81, 1)] 16 24 2 22 26 32 && chkS2N2One 77 16 22 17 18 [(52, 4), (62, 37), (63, 45), (9, 8), (53, 40), (82, 8), (85, 0)] [(34, 5), (24, 13), (25, 28), (5, 1), (46, 42), (77, 34), (73, 1)] 16 25 0 22 26 35 && chkS2N2One 78 10 22 6 19 [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)] [(60, 6), (81, 12), (61, 29), (8, 2), (51, 25), (60, 8), (81, 2)] 10 26 0 22 26 14 && chkS2N2One 79 16 22 1 6 [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] [(42, 4), (42, 12), (31, 28), (2, 0), (31, 24), (67, 8), (67, 0)] 16 27 16 22 28 8 && chkS2N2One 80 16 22 2 3 [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)] [(60, 5), (60, 13), (51, 28), (8, 1), (61, 24), (81, 9), (81, 1)] 16 27 0 22 29 8 && chkS2N2One 81 16 22 5 6 [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] [(43, 22), (32, 13), (22, 28), (3, 1), (44, 24), (72, 9), (68, 1)] 16 27 3 22 30 8 && chkS2N2One 82 16 22 0 7 [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)] [(60, 4), (60, 12), (61, 28), (8, 0), (51, 24), (81, 8), (81, 0)] 16 27 17 22 31 8 && chkS2N2One 83 16 22 6 9 [(32, 4), (43, 36), (44, 44), (3, 8), (22, 40), (68, 8), (72, 0)] [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] 16 29 16 22 28 32 && chkS2N2One 84 12 22 1 18 [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)] [(43, 5), (44, 13), (72, 28), (3, 18), (32, 24), (22, 9), (68, 18)] 12 28 0 22 30 45 && chkS2N2One 85 12 22 3 18 [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)] [(45, 20), (33, 13), (76, 28), (4, 18), (23, 24), (33, 9), (69, 18)] 12 28 16 22 32 44 && chkS2N2One 86 16 22 0 15 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(60, 4), (60, 12), (61, 28), (8, 0), (51, 24), (81, 8), (81, 0)] 16 29 17 22 31 32 && chkS2N2One 87 16 22 8 15 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(62, 23), (52, 13), (53, 28), (9, 1), (63, 25), (85, 9), (82, 1)] 16 29 2 22 32 8 && chkS2N2One 88 16 22 15 18 [(52, 4), (62, 37), (63, 45), (9, 8), (53, 40), (82, 8), (85, 0)] [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] 16 30 16 22 31 33 && chkS2N2One 89 10 22 11 18 [(54, 6), (86, 37), (64, 30), (10, 16), (55, 25), (54, 8), (86, 16)] [(34, 7), (77, 38), (25, 29), (5, 3), (46, 40), (24, 9), (73, 3)] 10 30 0 22 32 15 && chkS2N2One 90 10 22 0 19 [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)] [(62, 20), (85, 12), (63, 28), (9, 2), (53, 25), (52, 8), (82, 2)] 10 31 0 22 32 37 && chkS2N2One 91 16 22 0 1 [(42, 4), (42, 12), (31, 28), (2, 0), (31, 24), (67, 8), (67, 0)] [(60, 4), (60, 12), (61, 28), (8, 0), (51, 24), (81, 8), (81, 0)] 16 33 0 22 33 8 && chkS2N2One 92 16 22 0 3 [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)] [(60, 4), (60, 12), (61, 28), (8, 0), (51, 24), (81, 8), (81, 0)] 16 33 16 22 34 8 && chkS2N2One 93 16 22 3 6 [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)] 16 33 17 22 35 8 && chkS2N2One 94 16 22 6 7 [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)] [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] 16 33 2 22 36 8 && chkS2N2One 95 16 22 6 15 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] 16 34 2 22 36 32 && chkS2N2One 96 12 22 9 18 [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)] [(34, 22), (46, 36), (77, 44), (5, 18), (24, 24), (25, 9), (73, 18)] 12 35 0 22 36 45 && chkS2N2One 97 10 22 18 19 [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)] [(54, 6), (86, 37), (64, 30), (10, 16), (55, 25), (54, 8), (86, 16)] 10 36 0 22 36 14 && chkS2N2One 98 4 22 8 18 [(80, 4), (59, 14), (59, 30), (7, 4), (50, 26), (50, 10), (84, 0)] [(84, 7), (50, 13), (50, 29), (7, 3), (59, 25), (59, 9), (80, 3)] 4 37 0 22 37 7 && chkS2N2One 99 4 22 2 6 [(84, 6), (50, 12), (59, 29), (7, 2), (50, 25), (59, 8), (80, 2)] [(84, 5), (59, 13), (50, 28), (7, 1), (59, 24), (50, 9), (80, 1)] 4 38 0 22 40 0 && chkS2N2One 100 4 22 2 18 [(80, 4), (59, 14), (59, 30), (7, 4), (50, 26), (50, 10), (84, 0)] [(84, 5), (59, 13), (50, 28), (7, 1), (59, 24), (50, 9), (80, 1)] 4 39 0 22 39 5 && chkS2N2One 101 4 22 0 2 [(84, 5), (59, 13), (50, 28), (7, 1), (59, 24), (50, 9), (80, 1)] [(84, 4), (59, 12), (59, 28), (7, 0), (50, 24), (50, 8), (80, 0)] 4 41 0 22 43 4 && chkS2N2One 102 4 22 0 18 [(80, 4), (59, 14), (59, 30), (7, 4), (50, 26), (50, 10), (84, 0)] [(84, 4), (59, 12), (59, 28), (7, 0), (50, 24), (50, 8), (80, 0)] 4 42 0 22 42 4 && chkS2N2One 103 12 22 8 18 [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)] [(60, 23), (51, 13), (81, 29), (8, 19), (60, 25), (61, 9), (81, 19)] 12 37 0 22 37 30 && chkS2N2One 104 16 22 8 18 [(52, 4), (62, 37), (63, 45), (9, 8), (53, 40), (82, 8), (85, 0)] [(62, 23), (52, 13), (53, 28), (9, 1), (63, 25), (85, 9), (82, 1)] 16 37 0 22 37 9 && chkS2N2One 105 16 22 2 6 [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] [(60, 5), (60, 13), (51, 28), (8, 1), (61, 24), (81, 9), (81, 1)] 16 38 0 22 39 8 && chkS2N2One 106 12 22 2 18 [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)] [(60, 22), (61, 13), (81, 28), (8, 18), (60, 24), (51, 9), (81, 18)] 12 39 0 22 39 45 && chkS2N2One 107 16 22 6 18 [(52, 4), (62, 37), (63, 45), (9, 8), (53, 40), (82, 8), (85, 0)] [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] 16 39 16 22 39 32 && chkS2N2One 108 12 22 6 18 [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)] [(62, 6), (53, 13), (85, 29), (9, 19), (52, 25), (63, 8), (82, 19)] 12 39 16 22 40 24 && chkS2N2One 109 16 22 0 2 [(60, 5), (60, 13), (51, 28), (8, 1), (61, 24), (81, 9), (81, 1)] [(60, 4), (60, 12), (61, 28), (8, 0), (51, 24), (81, 8), (81, 0)] 16 41 0 22 41 8 && chkS2N2One 110 16 22 0 6 [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] [(60, 4), (60, 12), (61, 28), (8, 0), (51, 24), (81, 8), (81, 0)] 16 41 16 22 42 8 && chkS2N2One 111 16 22 6 8 [(62, 23), (52, 13), (53, 28), (9, 1), (63, 25), (85, 9), (82, 1)] [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] 16 41 2 22 43 8 && chkS2N2One 112 12 22 0 18 [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)] [(62, 4), (63, 12), (85, 28), (9, 18), (52, 24), (53, 9), (82, 18)] 12 42 0 22 43 44 && chkS2N2One 113 10 22 18 20 [(54, 7), (86, 39), (55, 29), (10, 18), (64, 26), (54, 9), (86, 18)] [(54, 6), (86, 37), (64, 30), (10, 16), (55, 25), (54, 8), (86, 16)] 10 43 0 22 43 14
def checkR1W : Bool := chkR1WOne 0 255 [(0, 2, 20719, 2917612, [(0, 13, 22, 1, 0, 0), (1, 13, 22, 0, 3, 0)]), (2, 2, 20719, 2917612, [(1, 13, 22, 2, 3, 1), (2, 13, 22, 1, 0, 0)]), (3, 2, 16319, 4687788, [(1, 13, 22, 3, 0, 16), (3, 13, 22, 1, 0, 0)]), (5, 2, 16319, 4687788, [(1, 13, 22, 5, 0, 18), (5, 13, 22, 1, 0, 0)]), (6, 2, 16319, 3704272, [(1, 13, 22, 6, 3, 2), (6, 13, 22, 1, 0, 0)]), (7, 2, 14119, 5418231, [(1, 13, 22, 7, 0, 2), (7, 13, 22, 1, 0, 0)]), (8, 2, 16319, 3704272, [(1, 13, 22, 8, 3, 3), (8, 13, 22, 1, 0, 0)]), (9, 2, 14119, 6300022, [(1, 13, 22, 9, 1, 0), (9, 13, 22, 1, 0, 0)]), (11, 2, 14119, 6300022, [(1, 13, 22, 11, 1, 1), (11, 13, 22, 1, 0, 0)]), (13, 1, 8569, 45670440, [(4, 4, 22, 1, 5, 0), (10, 10, 22, 1, 9, 2), (12, 12, 22, 1, 8, 18), (13, 13, 22, 1, 0, 0), (14, 14, 22, 1, 8, 16), (16, 16, 22, 1, 7, 0)]), (15, 2, 9719, 9152177, [(1, 13, 22, 15, 1, 2), (15, 13, 22, 1, 0, 0)]), (17, 2, 9719, 9152177, [(1, 13, 22, 17, 1, 3), (17, 13, 22, 1, 0, 0)]), (18, 2, 11919, 6141455, [(1, 13, 22, 18, 4, 0), (18, 13, 22, 1, 0, 0)]), (19, 2, 9719, 11806771, [(1, 13, 22, 19, 2, 0), (19, 13, 22, 1, 0, 0)]), (20, 2, 11919, 6141455, [(1, 13, 22, 20, 4, 1), (20, 13, 22, 1, 0, 0)]), (21, 2, 7519, 15261338, [(1, 13, 22, 21, 2, 16), (21, 13, 22, 1, 0, 0)]), (22, 1, 6369, 51954781, [(4, 4, 13, 1, 2, 4), (10, 10, 13, 1, 2, 12), (12, 12, 13, 1, 1, 28), (14, 13, 14, 1, 1, 24), (16, 13, 16, 1, 0, 8), (22, 13, 22, 1, 0, 0)]), (23, 2, 7519, 15261338, [(1, 13, 22, 23, 2, 18), (23, 13, 22, 1, 0, 0)]), (24, 2, 7519, 9735338, [(1, 13, 22, 24, 4, 2), (24, 13, 22, 1, 0, 0)]), (25, 2, 5319, 21573605, [(1, 13, 22, 25, 2, 2), (25, 13, 22, 1, 0, 0)]), (26, 2, 7519, 9735338, [(1, 13, 22, 26, 4, 3), (26, 13, 22, 1, 0, 0)])] && chkR1WOne 1 338 [(0, 2, 18519, 3936498, [(0, 13, 22, 9, 1, 0), (9, 13, 22, 0, 3, 0)]), (1, 2, 14119, 6300022, [(1, 13, 22, 9, 1, 0), (9, 13, 22, 1, 0, 0)]), (2, 2, 14119, 5163256, [(2, 13, 22, 9, 1, 0), (9, 13, 22, 2, 3, 1)]), (3, 2, 14119, 6300022, [(3, 13, 22, 9, 1, 0), (9, 13, 22, 3, 0, 16)]), (5, 2, 9719, 9152177, [(5, 13, 22, 9, 1, 0), (9, 13, 22, 5, 0, 18)]), (6, 2, 14119, 5163256, [(6, 13, 22, 9, 1, 0), (9, 13, 22, 6, 3, 2)]), (7, 2, 9719, 9152177, [(7, 13, 22, 9, 1, 0), (9, 13, 22, 7, 0, 2)]), (8, 2, 9719, 7500772, [(8, 13, 22, 9, 1, 0), (9, 13, 22, 8, 3, 3)]), (11, 2, 9719, 10433173, [(9, 13, 22, 11, 1, 1), (11, 13, 22, 9, 1, 0)]), (13, 1, 6369, 76000943, [(4, 4, 22, 9, 6, 0), (10, 10, 22, 9, 10, 2), (12, 12, 22, 9, 10, 18), (13, 13, 22, 9, 1, 0), (14, 14, 22, 9, 8, 24), (16, 16, 22, 9, 8, 8)]), (15, 2, 9719, 10433173, [(9, 13, 22, 15, 1, 2), (15, 13, 22, 9, 1, 0)]), (17, 2, 5319, 19063734, [(9, 13, 22, 17, 1, 3), (17, 13, 22, 9, 1, 0)]), (18, 2, 14119, 6066294, [(9, 13, 22, 18, 4, 0), (18, 13, 22, 9, 1, 0)]), (19, 2, 9719, 13087767, [(9, 13, 22, 19, 2, 0), (19, 13, 22, 9, 1, 0)]), (20, 2, 9719, 8812636, [(9, 13, 22, 20, 4, 1), (20, 13, 22, 9, 1, 0)]), (21, 2, 9719, 13087767, [(9, 13, 22, 21, 2, 16), (21, 13, 22, 9, 1, 0)]), (22, 1, 6369, 51954781, [(4, 4, 13, 9, 1, 4), (10, 10, 13, 9, 2, 36), (12, 12, 13, 9, 2, 44), (14, 13, 14, 9, 0, 40), (16, 13, 16, 9, 0, 32), (22, 13, 22, 9, 1, 0)]), (23, 2, 5319, 23914270, [(9, 13, 22, 23, 2, 18), (23, 13, 22, 9, 1, 0)]), (24, 2, 9719, 8812636, [(9, 13, 22, 24, 4, 2), (24, 13, 22, 9, 1, 0)]), (25, 2, 5319, 23914270, [(9, 13, 22, 25, 2, 2), (25, 13, 22, 9, 1, 0)]), (26, 2, 5319, 16102651, [(9, 13, 22, 26, 4, 3), (26, 13, 22, 9, 1, 0)])] && chkR1WOne 2 510 [(0, 2, 11919, 8280897, [(0, 13, 22, 19, 2, 0), (19, 13, 22, 0, 3, 0)]), (1, 2, 9719, 11806771, [(1, 13, 22, 19, 2, 0), (19, 13, 22, 1, 0, 0)]), (2, 2, 11919, 8280897, [(2, 13, 22, 19, 2, 0), (19, 13, 22, 2, 3, 1)]), (3, 2, 7519, 15261338, [(3, 13, 22, 19, 2, 0), (19, 13, 22, 3, 0, 16)]), (5, 2, 7519, 15261338, [(5, 13, 22, 19, 2, 0), (19, 13, 22, 5, 0, 18)]), (6, 2, 7519, 13126746, [(6, 13, 22, 19, 2, 0), (19, 13, 22, 6, 3, 2)]), (7, 2, 5319, 21573605, [(7, 13, 22, 19, 2, 0), (19, 13, 22, 7, 0, 2)]), (8, 2, 7519, 13126746, [(8, 13, 22, 19, 2, 0), (19, 13, 22, 8, 3, 3)]), (9, 2, 9719, 13087767, [(9, 13, 22, 19, 2, 0), (19, 13, 22, 9, 1, 0)]), (11, 2, 9719, 13087767, [(11, 13, 22, 19, 2, 0), (19, 13, 22, 11, 1, 1)]), (13, 1, 4169, 153957784, [(4, 4, 22, 19, 5, 4), (10, 10, 22, 19, 11, 0), (12, 12, 22, 19, 10, 28), (13, 13, 22, 19, 2, 0), (14, 14, 22, 19, 10, 24), (16, 16, 22, 19, 9, 8)]), (15, 2, 5319, 23914270, [(15, 13, 22, 19, 2, 0), (19, 13, 22, 15, 1, 2)]), (17, 2, 5319, 23914270, [(17, 13, 22, 19, 2, 0), (19, 13, 22, 17, 1, 3)]), (18, 2, 11919, 9350617, [(18, 13, 22, 19, 2, 0), (19, 13, 22, 18, 4, 0)]), (20, 2, 11919, 9350617, [(19, 13, 22, 20, 4, 1), (20, 13, 22, 19, 2, 0)]), (21, 2, 7519, 20348451, [(19, 13, 22, 21, 2, 16), (21, 13, 22, 19, 2, 0)]), (22, 1, 6369, 51954781, [(4, 4, 13, 19, 0, 4), (10, 10, 13, 19, 2, 14), (12, 12, 13, 19, 1, 30), (14, 13, 14, 19, 1, 26), (16, 13, 16, 19, 0, 10), (22, 13, 22, 19, 2, 0)]), (23, 2, 7519, 20348451, [(19, 13, 22, 23, 2, 18), (23, 13, 22, 19, 2, 0)]), (24, 2, 7519, 14822450, [(19, 13, 22, 24, 4, 2), (24, 13, 22, 19, 2, 0)]), (25, 2, 5319, 28764806, [(19, 13, 22, 25, 2, 2), (25, 13, 22, 19, 2, 0)]), (26, 2, 7519, 14822450, [(19, 13, 22, 26, 4, 3), (26, 13, 22, 19, 2, 0)])] && chkR1WOne 3 148 [(1, 2, 20719, 2917612, [(0, 13, 22, 1, 0, 0), (1, 13, 22, 0, 3, 0)]), (2, 2, 20719, 2142961, [(0, 13, 22, 2, 3, 1), (2, 13, 22, 0, 3, 0)]), (3, 2, 20719, 2917612, [(0, 13, 22, 3, 0, 16), (3, 13, 22, 0, 3, 0)]), (5, 2, 16319, 3704272, [(0, 13, 22, 5, 0, 18), (5, 13, 22, 0, 3, 0)]), (6, 2, 20719, 2142961, [(0, 13, 22, 6, 3, 2), (6, 13, 22, 0, 3, 0)]), (7, 2, 16319, 3704272, [(0, 13, 22, 7, 0, 2), (7, 13, 22, 0, 3, 0)]), (8, 2, 16319, 2720755, [(0, 13, 22, 8, 3, 3), (8, 13, 22, 0, 3, 0)]), (9, 2, 18519, 3936498, [(0, 13, 22, 9, 1, 0), (9, 13, 22, 0, 3, 0)]), (11, 2, 14119, 5163256, [(0, 13, 22, 11, 1, 1), (11, 13, 22, 0, 3, 0)]), (13, 1, 10769, 20586870, [(4, 4, 22, 0, 12, 0), (10, 10, 22, 0, 14, 2), (12, 12, 22, 0, 14, 18), (13, 13, 22, 0, 3, 0), (14, 14, 22, 0, 13, 16), (16, 16, 22, 0, 13, 0)]), (15, 2, 14119, 5163256, [(0, 13, 22, 15, 1, 2), (15, 13, 22, 0, 3, 0)]), (17, 2, 9719, 7500772, [(0, 13, 22, 17, 1, 3), (17, 13, 22, 0, 3, 0)]), (18, 2, 16319, 3502053, [(0, 13, 22, 18, 4, 0), (18, 13, 22, 0, 3, 0)]), (19, 2, 11919, 8280897, [(0, 13, 22, 19, 2, 0), (19, 13, 22, 0, 3, 0)]), (20, 2, 11919, 4794866, [(0, 13, 22, 20, 4, 1), (20, 13, 22, 0, 3, 0)]), (21, 2, 11919, 8280897, [(0, 13, 22, 21, 2, 16), (21, 13, 22, 0, 3, 0)]), (22, 1, 8569, 20008169, [(4, 4, 13, 0, 4, 4), (10, 10, 13, 0, 4, 12), (12, 12, 13, 0, 4, 28), (14, 13, 14, 0, 3, 24), (16, 13, 16, 0, 3, 8), (22, 13, 22, 0, 3, 0)]), (23, 2, 7519, 13126746, [(0, 13, 22, 23, 2, 18), (23, 13, 22, 0, 3, 0)]), (24, 2, 11919, 4794866, [(0, 13, 22, 24, 4, 2), (24, 13, 22, 0, 3, 0)]), (25, 2, 7519, 13126746, [(0, 13, 22, 25, 2, 2), (25, 13, 22, 0, 3, 0)]), (26, 2, 7519, 7600745, [(0, 13, 22, 26, 4, 3), (26, 13, 22, 0, 3, 0)])] && chkR1WOne 4 233 [(0, 2, 16319, 3502053, [(0, 13, 22, 18, 4, 0), (18, 13, 22, 0, 3, 0)]), (1, 2, 11919, 6141455, [(1, 13, 22, 18, 4, 0), (18, 13, 22, 1, 0, 0)]), (2, 2, 11919, 4794866, [(2, 13, 22, 18, 4, 0), (18, 13, 22, 2, 3, 1)]), (3, 2, 11919, 6141455, [(3, 13, 22, 18, 4, 0), (18, 13, 22, 3, 0, 16)]), (5, 2, 7519, 9735338, [(5, 13, 22, 18, 4, 0), (18, 13, 22, 5, 0, 18)]), (6, 2, 11919, 4794866, [(6, 13, 22, 18, 4, 0), (18, 13, 22, 6, 3, 2)]), (7, 2, 7519, 9735338, [(7, 13, 22, 18, 4, 0), (18, 13, 22, 7, 0, 2)]), (8, 2, 7519, 7600745, [(8, 13, 22, 18, 4, 0), (18, 13, 22, 8, 3, 3)]), (9, 2, 14119, 6066294, [(9, 13, 22, 18, 4, 0), (18, 13, 22, 9, 1, 0)]), (11, 2, 9719, 8812636, [(11, 13, 22, 18, 4, 0), (18, 13, 22, 11, 1, 1)]), (13, 1, 6369, 49152144, [(4, 4, 22, 18, 12, 4), (10, 10, 22, 18, 15, 16), (12, 12, 22, 18, 15, 0), (13, 13, 22, 18, 4, 0), (14, 14, 22, 18, 14, 24), (16, 16, 22, 18, 14, 8)]), (15, 2, 9719, 8812636, [(15, 13, 22, 18, 4, 0), (18, 13, 22, 15, 1, 2)]), (17, 2, 5319, 16102651, [(17, 13, 22, 18, 4, 0), (18, 13, 22, 17, 1, 3)]), (19, 2, 11919, 9350617, [(18, 13, 22, 19, 2, 0), (19, 13, 22, 18, 4, 0)]), (20, 2, 11919, 5864586, [(18, 13, 22, 20, 4, 1), (20, 13, 22, 18, 4, 0)]), (21, 2, 11919, 9350617, [(18, 13, 22, 21, 2, 16), (21, 13, 22, 18, 4, 0)]), (22, 1, 8569, 20008169, [(4, 4, 13, 18, 3, 4), (10, 10, 13, 18, 4, 14), (12, 12, 13, 18, 4, 30), (14, 13, 14, 18, 3, 26), (16, 13, 16, 18, 3, 10), (22, 13, 22, 18, 4, 0)]), (23, 2, 7519, 14822450, [(18, 13, 22, 23, 2, 18), (23, 13, 22, 18, 4, 0)]), (24, 2, 11919, 5864586, [(18, 13, 22, 24, 4, 2), (24, 13, 22, 18, 4, 0)]), (25, 2, 7519, 14822450, [(18, 13, 22, 25, 2, 2), (25, 13, 22, 18, 4, 0)]), (26, 2, 7519, 9296449, [(18, 13, 22, 26, 4, 3), (26, 13, 22, 18, 4, 0)])] && chkR1WOne 5 762 [(0, 2, 14119, 12281324, [(0, 4, 22, 1, 5, 0), (1, 4, 22, 0, 12, 0)]), (2, 2, 14119, 12281324, [(1, 4, 22, 2, 12, 1), (2, 4, 22, 1, 5, 0)]), (3, 2, 9719, 23520939, [(1, 4, 22, 3, 5, 16), (3, 4, 22, 1, 5, 0)]), (4, 1, 8569, 45670440, [(4, 4, 22, 1, 5, 0), (10, 10, 22, 1, 9, 2), (12, 12, 22, 1, 8, 18), (13, 13, 22, 1, 0, 0), (14, 14, 22, 1, 8, 16), (16, 16, 22, 1, 7, 0)]), (5, 2, 9719, 23520939, [(1, 4, 22, 5, 5, 18), (5, 4, 22, 1, 5, 0)]), (6, 2, 9719, 17841342, [(1, 4, 22, 6, 12, 2), (6, 4, 22, 1, 5, 0)]), (7, 2, 7519, 30402980, [(1, 4, 22, 7, 5, 2), (7, 4, 22, 1, 5, 0)]), (8, 2, 9719, 17841342, [(1, 4, 22, 8, 12, 3), (8, 4, 22, 1, 5, 0)]), (9, 2, 9719, 22270810, [(1, 4, 22, 9, 6, 0), (9, 4, 22, 1, 5, 0)]), (11, 2, 9719, 22270810, [(1, 4, 22, 11, 6, 1), (11, 4, 22, 1, 5, 0)]), (15, 2, 5319, 40693740, [(1, 4, 22, 15, 6, 2), (15, 4, 22, 1, 5, 0)]), (17, 2, 5319, 40693740, [(1, 4, 22, 17, 6, 3), (17, 4, 22, 1, 5, 0)]), (18, 2, 9719, 17841342, [(1, 4, 22, 18, 12, 4), (18, 4, 22, 1, 5, 0)]), (19, 2, 7519, 30402980, [(1, 4, 22, 19, 5, 4), (19, 4, 22, 1, 5, 0)]), (20, 2, 9719, 17841342, [(1, 4, 22, 20, 12, 5), (20, 4, 22, 1, 5, 0)]), (21, 2, 5319, 42978004, [(1, 4, 22, 21, 5, 20), (21, 4, 22, 1, 5, 0)]), (22, 1, 4169, 153957784, [(10, 4, 10, 1, 11, 4), (12, 4, 12, 1, 10, 30), (13, 4, 13, 1, 2, 4), (14, 4, 14, 1, 10, 26), (16, 4, 16, 1, 9, 10), (22, 4, 22, 1, 5, 0)]), (23, 2, 5319, 42978004, [(1, 4, 22, 23, 5, 22), (23, 4, 22, 1, 5, 0)]), (24, 2, 5319, 32600113, [(1, 4, 22, 24, 12, 6), (24, 4, 22, 1, 5, 0)]), (25, 2, 3119, 73292723, [(1, 4, 22, 25, 5, 6), (25, 4, 22, 1, 5, 0)]), (26, 2, 5319, 32600113, [(1, 4, 22, 26, 12, 7), (26, 4, 22, 1, 5, 0)])] && chkR1WOne 6 681 [(0, 2, 14119, 11420781, [(0, 4, 22, 9, 6, 0), (9, 4, 22, 0, 12, 0)]), (1, 2, 9719, 22270810, [(1, 4, 22, 9, 6, 0), (9, 4, 22, 1, 5, 0)]), (2, 2, 9719, 16591214, [(2, 4, 22, 9, 6, 0), (9, 4, 22, 2, 12, 1)]), (3, 2, 9719, 22270810, [(3, 4, 22, 9, 6, 0), (9, 4, 22, 3, 5, 16)]), (4, 1, 6369, 76000943, [(4, 4, 22, 9, 6, 0), (10, 10, 22, 9, 10, 2), (12, 12, 22, 9, 10, 18), (13, 13, 22, 9, 1, 0), (14, 14, 22, 9, 8, 24), (16, 16, 22, 9, 8, 8)]), (5, 2, 5319, 40693740, [(5, 4, 22, 9, 6, 0), (9, 4, 22, 5, 5, 18)]), (6, 2, 9719, 16591214, [(6, 4, 22, 9, 6, 0), (9, 4, 22, 6, 12, 2)]), (7, 2, 5319, 40693740, [(7, 4, 22, 9, 6, 0), (9, 4, 22, 7, 5, 2)]), (8, 2, 5319, 30315849, [(8, 4, 22, 9, 6, 0), (9, 4, 22, 8, 12, 3)]), (11, 2, 7519, 27171167, [(9, 4, 22, 11, 6, 1), (11, 4, 22, 9, 6, 0)]), (15, 2, 7519, 27171167, [(9, 4, 22, 15, 6, 2), (15, 4, 22, 9, 6, 0)]), (17, 2, 3119, 65501764, [(9, 4, 22, 17, 6, 3), (17, 4, 22, 9, 6, 0)]), (18, 2, 14119, 11420781, [(9, 4, 22, 18, 12, 4), (18, 4, 22, 9, 6, 0)]), (19, 2, 9719, 22270810, [(9, 4, 22, 19, 5, 4), (19, 4, 22, 9, 6, 0)]), (20, 2, 9719, 16591214, [(9, 4, 22, 20, 12, 5), (20, 4, 22, 9, 6, 0)]), (21, 2, 9719, 22270810, [(9, 4, 22, 21, 5, 20), (21, 4, 22, 9, 6, 0)]), (22, 1, 6369, 76000943, [(10, 4, 10, 9, 10, 6), (12, 4, 12, 9, 10, 22), (13, 4, 13, 9, 1, 4), (14, 4, 14, 9, 8, 26), (16, 4, 16, 9, 8, 10), (22, 4, 22, 9, 6, 0)]), (23, 2, 5319, 40693740, [(9, 4, 22, 23, 5, 22), (23, 4, 22, 9, 6, 0)]), (24, 2, 9719, 16591214, [(9, 4, 22, 24, 12, 6), (24, 4, 22, 9, 6, 0)]), (25, 2, 5319, 40693740, [(9, 4, 22, 25, 5, 6), (25, 4, 22, 9, 6, 0)]), (26, 2, 5319, 30315849, [(9, 4, 22, 26, 12, 7), (26, 4, 22, 9, 6, 0)])] && chkR1WOne 7 289 [(0, 2, 25119, 2830527, [(0, 16, 22, 1, 7, 0), (1, 16, 22, 0, 13, 0)]), (2, 2, 25119, 2830527, [(1, 16, 22, 2, 13, 1), (2, 16, 22, 1, 7, 0)]), (3, 2, 18519, 5386360, [(1, 16, 22, 3, 8, 0), (3, 16, 22, 1, 7, 0)]), (5, 2, 18519, 5386360, [(1, 16, 22, 5, 8, 1), (5, 16, 22, 1, 7, 0)]), (6, 2, 16319, 5257676, [(1, 16, 22, 6, 14, 0), (6, 16, 22, 1, 7, 0)]), (7, 2, 14119, 8924145, [(1, 16, 22, 7, 9, 0), (7, 16, 22, 1, 7, 0)]), (8, 2, 16319, 5257676, [(1, 16, 22, 8, 14, 1), (8, 16, 22, 1, 7, 0)]), (9, 2, 18519, 5386360, [(1, 16, 22, 9, 8, 8), (9, 16, 22, 1, 7, 0)]), (11, 2, 18519, 5386360, [(1, 16, 22, 11, 8, 9), (11, 16, 22, 1, 7, 0)]), (15, 2, 9719, 15696060, [(1, 16, 22, 15, 10, 0), (15, 16, 22, 1, 7, 0)]), (16, 1, 8569, 45670440, [(4, 4, 22, 1, 5, 0), (10, 10, 22, 1, 9, 2), (12, 12, 22, 1, 8, 18), (13, 13, 22, 1, 0, 0), (14, 14, 22, 1, 8, 16), (16, 16, 22, 1, 7, 0)]), (17, 2, 9719, 15696060, [(1, 16, 22, 17, 10, 1), (17, 16, 22, 1, 7, 0)]), (18, 2, 16319, 5257676, [(1, 16, 22, 18, 14, 8), (18, 16, 22, 1, 7, 0)]), (19, 2, 14119, 8924145, [(1, 16, 22, 19, 9, 8), (19, 16, 22, 1, 7, 0)]), (20, 2, 16319, 5257676, [(1, 16, 22, 20, 14, 9), (20, 16, 22, 1, 7, 0)]), (21, 2, 9719, 15696060, [(1, 16, 22, 21, 10, 8), (21, 16, 22, 1, 7, 0)]), (22, 1, 8569, 45670440, [(4, 4, 16, 1, 9, 10), (10, 10, 16, 1, 5, 8), (12, 12, 16, 1, 8, 34), (13, 13, 16, 1, 0, 8), (14, 14, 16, 1, 8, 32), (22, 16, 22, 1, 7, 0)]), (23, 2, 9719, 15696060, [(1, 16, 22, 23, 10, 9), (23, 16, 22, 1, 7, 0)]), (24, 2, 7519, 14682804, [(1, 16, 22, 24, 15, 17), (24, 16, 22, 1, 7, 0)]), (25, 2, 5319, 36350818, [(1, 16, 22, 25, 11, 2), (25, 16, 22, 1, 7, 0)]), (26, 2, 7519, 14682804, [(1, 16, 22, 26, 15, 19), (26, 16, 22, 1, 7, 0)])] && chkR1WOne 8 376 [(0, 2, 22919, 3671627, [(0, 16, 22, 3, 8, 0), (3, 16, 22, 0, 13, 0)]), (1, 2, 18519, 5386360, [(1, 16, 22, 3, 8, 0), (3, 16, 22, 1, 7, 0)]), (2, 2, 18519, 4543982, [(2, 16, 22, 3, 8, 0), (3, 16, 22, 2, 13, 1)]), (5, 2, 14119, 7989235, [(3, 16, 22, 5, 8, 1), (5, 16, 22, 3, 8, 0)]), (6, 2, 18519, 5337762, [(3, 16, 22, 6, 14, 0), (6, 16, 22, 3, 8, 0)]), (7, 2, 14119, 9848432, [(3, 16, 22, 7, 9, 0), (7, 16, 22, 3, 8, 0)]), (8, 2, 14119, 7001205, [(3, 16, 22, 8, 14, 1), (8, 16, 22, 3, 8, 0)]), (9, 2, 16319, 6912189, [(3, 16, 22, 9, 8, 8), (9, 16, 22, 3, 8, 0)]), (11, 2, 11919, 9463882, [(3, 16, 22, 11, 8, 9), (11, 16, 22, 3, 8, 0)]), (15, 2, 11919, 13893784, [(3, 16, 22, 15, 10, 0), (15, 16, 22, 3, 8, 0)]), (16, 1, 8569, 45670440, [(4, 4, 22, 3, 5, 16), (10, 10, 22, 3, 8, 2), (12, 12, 22, 3, 9, 18), (13, 13, 22, 3, 0, 16), (14, 14, 22, 3, 7, 16), (16, 16, 22, 3, 8, 0)]), (17, 2, 7519, 22024206, [(3, 16, 22, 17, 10, 1), (17, 16, 22, 3, 8, 0)]), (18, 2, 14119, 7001205, [(3, 16, 22, 18, 14, 8), (18, 16, 22, 3, 8, 0)]), (19, 2, 9719, 14307028, [(3, 16, 22, 19, 9, 8), (19, 16, 22, 3, 8, 0)]), (20, 2, 9719, 10170800, [(3, 16, 22, 20, 14, 9), (20, 16, 22, 3, 8, 0)]), (21, 2, 9719, 17038790, [(3, 16, 22, 21, 10, 8), (21, 16, 22, 3, 8, 0)]), (22, 1, 6369, 76000943, [(4, 4, 16, 3, 10, 10), (10, 10, 16, 3, 6, 8), (12, 12, 16, 3, 10, 34), (13, 13, 16, 3, 1, 8), (14, 14, 16, 3, 8, 40), (22, 16, 22, 3, 8, 0)]), (23, 2, 5319, 31133672, [(3, 16, 22, 23, 10, 9), (23, 16, 22, 3, 8, 0)]), (24, 2, 9719, 12701925, [(3, 16, 22, 24, 15, 17), (24, 16, 22, 3, 8, 0)]), (25, 2, 5319, 38804287, [(3, 16, 22, 25, 11, 2), (25, 16, 22, 3, 8, 0)]), (26, 2, 5319, 23209250, [(3, 16, 22, 26, 15, 19), (26, 16, 22, 3, 8, 0)])] && chkR1WOne 9 551 [(0, 2, 16319, 6765121, [(0, 16, 22, 7, 9, 0), (7, 16, 22, 0, 13, 0)]), (1, 2, 14119, 8924145, [(1, 16, 22, 7, 9, 0), (7, 16, 22, 1, 7, 0)]), (2, 2, 16319, 6765121, [(2, 16, 22, 7, 9, 0), (7, 16, 22, 2, 13, 1)]), (3, 2, 14119, 9848432, [(3, 16, 22, 7, 9, 0), (7, 16, 22, 3, 8, 0)]), (5, 2, 14119, 9848432, [(5, 16, 22, 7, 9, 0), (7, 16, 22, 5, 8, 1)]), (6, 2, 16319, 7665911, [(6, 16, 22, 7, 9, 0), (7, 16, 22, 6, 14, 0)]), (8, 2, 16319, 7665911, [(7, 16, 22, 8, 14, 1), (8, 16, 22, 7, 9, 0)]), (9, 2, 9719, 14307028, [(7, 16, 22, 9, 8, 8), (9, 16, 22, 7, 9, 0)]), (11, 2, 9719, 14307028, [(7, 16, 22, 11, 8, 9), (11, 16, 22, 7, 9, 0)]), (15, 2, 9719, 19739686, [(7, 16, 22, 15, 10, 0), (15, 16, 22, 7, 9, 0)]), (16, 1, 8569, 45670440, [(4, 4, 22, 7, 5, 2), (10, 10, 22, 7, 7, 2), (12, 12, 22, 7, 8, 19), (13, 13, 22, 7, 0, 2), (14, 14, 22, 7, 8, 17), (16, 16, 22, 7, 9, 0)]), (17, 2, 9719, 19739686, [(7, 16, 22, 17, 10, 1), (17, 16, 22, 7, 9, 0)]), (18, 2, 7519, 16637851, [(7, 16, 22, 18, 14, 8), (18, 16, 22, 7, 9, 0)]), (19, 2, 5319, 31077271, [(7, 16, 22, 19, 9, 8), (19, 16, 22, 7, 9, 0)]), (20, 2, 7519, 16637851, [(7, 16, 22, 20, 14, 9), (20, 16, 22, 7, 9, 0)]), (21, 2, 5319, 36068810, [(7, 16, 22, 21, 10, 8), (21, 16, 22, 7, 9, 0)]), (22, 1, 4169, 153957784, [(4, 4, 16, 7, 11, 6), (10, 10, 16, 7, 5, 12), (12, 12, 16, 7, 10, 44), (13, 13, 16, 7, 2, 8), (14, 14, 16, 7, 10, 40), (22, 16, 22, 7, 9, 0)]), (23, 2, 5319, 36068810, [(7, 16, 22, 23, 10, 9), (23, 16, 22, 7, 9, 0)]), (24, 2, 7519, 19909563, [(7, 16, 22, 24, 15, 17), (24, 16, 22, 7, 9, 0)]), (25, 2, 5319, 43739425, [(7, 16, 22, 25, 11, 2), (25, 16, 22, 7, 9, 0)]), (26, 2, 7519, 19909563, [(7, 16, 22, 26, 15, 19), (26, 16, 22, 7, 9, 0)])] && chkR1WOne 10 728 [(0, 2, 14119, 9699696, [(0, 16, 22, 15, 10, 0), (15, 16, 22, 0, 13, 0)]), (1, 2, 9719, 15696060, [(1, 16, 22, 15, 10, 0), (15, 16, 22, 1, 7, 0)]), (2, 2, 9719, 14090956, [(2, 16, 22, 15, 10, 0), (15, 16, 22, 2, 13, 1)]), (3, 2, 11919, 13893784, [(3, 16, 22, 15, 10, 0), (15, 16, 22, 3, 8, 0)]), (5, 2, 7519, 22024206, [(5, 16, 22, 15, 10, 0), (15, 16, 22, 5, 8, 1)]), (6, 2, 14119, 10740846, [(6, 16, 22, 15, 10, 0), (15, 16, 22, 6, 14, 0)]), (7, 2, 9719, 19739686, [(7, 16, 22, 15, 10, 0), (15, 16, 22, 7, 9, 0)]), (8, 2, 9719, 15603458, [(8, 16, 22, 15, 10, 0), (15, 16, 22, 8, 14, 1)]), (9, 2, 9719, 17038790, [(9, 16, 22, 15, 10, 0), (15, 16, 22, 9, 8, 8)]), (11, 2, 5319, 31133672, [(11, 16, 22, 15, 10, 0), (15, 16, 22, 11, 8, 9)]), (16, 1, 6369, 76000943, [(4, 4, 22, 15, 6, 2), (10, 10, 22, 15, 8, 12), (12, 12, 22, 15, 10, 19), (13, 13, 22, 15, 1, 2), (14, 14, 22, 15, 8, 25), (16, 16, 22, 15, 10, 0)]), (17, 2, 5319, 41060350, [(15, 16, 22, 17, 10, 1), (17, 16, 22, 15, 10, 0)]), (18, 2, 9719, 15603458, [(15, 16, 22, 18, 14, 8), (18, 16, 22, 15, 10, 0)]), (19, 2, 5319, 36068810, [(15, 16, 22, 19, 9, 8), (19, 16, 22, 15, 10, 0)]), (20, 2, 5319, 28510999, [(15, 16, 22, 20, 14, 9), (20, 16, 22, 15, 10, 0)]), (21, 2, 7519, 29046416, [(15, 16, 22, 21, 10, 8), (21, 16, 22, 15, 10, 0)]), (22, 1, 4169, 153957784, [(4, 4, 16, 15, 10, 4), (10, 10, 16, 15, 5, 36), (12, 12, 16, 15, 11, 32), (13, 13, 16, 15, 2, 32), (14, 14, 16, 15, 9, 40), (22, 16, 22, 15, 10, 0)]), (23, 2, 3119, 70022444, [(15, 16, 22, 23, 10, 9), (23, 16, 22, 15, 10, 0)]), (24, 2, 9719, 18134582, [(15, 16, 22, 24, 15, 17), (24, 16, 22, 15, 10, 0)]), (25, 2, 5319, 48730965, [(15, 16, 22, 25, 11, 2), (25, 16, 22, 15, 10, 0)]), (26, 2, 5319, 33135928, [(15, 16, 22, 26, 15, 19), (26, 16, 22, 15, 10, 0)])] && chkR1WOne 11 1000 [(0, 2, 7519, 25595159, [(0, 10, 22, 19, 11, 0), (19, 10, 22, 0, 14, 2)]), (1, 2, 5319, 43739425, [(1, 10, 22, 19, 11, 0), (19, 10, 22, 1, 9, 2)]), (2, 2, 7519, 25595159, [(2, 10, 22, 19, 11, 0), (19, 10, 22, 2, 14, 3)]), (3, 2, 5319, 38804287, [(3, 10, 22, 19, 11, 0), (19, 10, 22, 3, 8, 2)]), (5, 2, 5319, 38804287, [(5, 10, 22, 19, 11, 0), (19, 10, 22, 5, 8, 3)]), (6, 2, 7519, 23640112, [(6, 10, 22, 19, 11, 0), (19, 10, 22, 6, 13, 2)]), (7, 2, 5319, 36350818, [(7, 10, 22, 19, 11, 0), (19, 10, 22, 7, 7, 2)]), (8, 2, 7519, 23640112, [(8, 10, 22, 19, 11, 0), (19, 10, 22, 8, 13, 3)]), (9, 2, 5319, 48730965, [(9, 10, 22, 19, 11, 0), (19, 10, 22, 9, 10, 2)]), (10, 1, 4169, 153957784, [(4, 4, 22, 19, 5, 4), (10, 10, 22, 19, 11, 0), (12, 12, 22, 19, 10, 28), (13, 13, 22, 19, 2, 0), (14, 14, 22, 19, 10, 24), (16, 16, 22, 19, 9, 8)]), (11, 2, 5319, 48730965, [(11, 10, 22, 19, 11, 0), (19, 10, 22, 11, 10, 3)]), (15, 2, 5319, 38804287, [(15, 10, 22, 19, 11, 0), (19, 10, 22, 15, 8, 12)]), (17, 2, 5319, 38804287, [(17, 10, 22, 19, 11, 0), (19, 10, 22, 17, 8, 13)]), (18, 2, 7519, 28866871, [(18, 10, 22, 19, 11, 0), (19, 10, 22, 18, 15, 16)]), (20, 2, 7519, 28866871, [(19, 10, 22, 20, 15, 18), (20, 10, 22, 19, 11, 0)]), (21, 2, 5319, 48730965, [(19, 10, 22, 21, 10, 12), (21, 10, 22, 19, 11, 0)]), (22, 1, 4169, 153957784, [(4, 4, 10, 19, 9, 6), (12, 10, 12, 19, 10, 47), (13, 10, 13, 19, 2, 14), (14, 10, 14, 19, 10, 43), (16, 10, 16, 19, 5, 10), (22, 10, 22, 19, 11, 0)]), (23, 2, 5319, 48730965, [(19, 10, 22, 23, 10, 13), (23, 10, 22, 19, 11, 0)]), (24, 2, 7519, 25595159, [(19, 10, 22, 24, 14, 12), (24, 10, 22, 19, 11, 0)]), (25, 2, 5319, 43739425, [(19, 10, 22, 25, 9, 12), (25, 10, 22, 19, 11, 0)]), (26, 2, 7519, 25595159, [(19, 10, 22, 26, 14, 13), (26, 10, 22, 19, 11, 0)])] && chkR1WOne 12 394 [(1, 2, 14119, 12281324, [(0, 4, 22, 1, 5, 0), (1, 4, 22, 0, 12, 0)]), (2, 2, 14119, 8371698, [(0, 4, 22, 2, 12, 1), (2, 4, 22, 0, 12, 0)]), (3, 2, 14119, 12281324, [(0, 4, 22, 3, 5, 16), (3, 4, 22, 0, 12, 0)]), (4, 1, 10769, 20586870, [(4, 4, 22, 0, 12, 0), (10, 10, 22, 0, 14, 2), (12, 12, 22, 0, 14, 18), (13, 13, 22, 0, 3, 0), (14, 14, 22, 0, 13, 16), (16, 16, 22, 0, 13, 0)]), (5, 2, 9719, 17841342, [(0, 4, 22, 5, 5, 18), (5, 4, 22, 0, 12, 0)]), (6, 2, 14119, 8371698, [(0, 4, 22, 6, 12, 2), (6, 4, 22, 0, 12, 0)]), (7, 2, 9719, 17841342, [(0, 4, 22, 7, 5, 2), (7, 4, 22, 0, 12, 0)]), (8, 2, 9719, 12161746, [(0, 4, 22, 8, 12, 3), (8, 4, 22, 0, 12, 0)]), (9, 2, 14119, 11420781, [(0, 4, 22, 9, 6, 0), (9, 4, 22, 0, 12, 0)]), (11, 2, 9719, 16591214, [(0, 4, 22, 11, 6, 1), (11, 4, 22, 0, 12, 0)]), (15, 2, 9719, 16591214, [(0, 4, 22, 15, 6, 2), (15, 4, 22, 0, 12, 0)]), (17, 2, 5319, 30315849, [(0, 4, 22, 17, 6, 3), (17, 4, 22, 0, 12, 0)]), (18, 2, 14119, 8371698, [(0, 4, 22, 18, 12, 4), (18, 4, 22, 0, 12, 0)]), (19, 2, 9719, 17841342, [(0, 4, 22, 19, 5, 4), (19, 4, 22, 0, 12, 0)]), (20, 2, 9719, 12161746, [(0, 4, 22, 20, 12, 5), (20, 4, 22, 0, 12, 0)]), (21, 2, 9719, 17841342, [(0, 4, 22, 21, 5, 20), (21, 4, 22, 0, 12, 0)]), (22, 1, 6369, 49152144, [(10, 4, 10, 0, 15, 20), (12, 4, 12, 0, 15, 4), (13, 4, 13, 0, 4, 4), (14, 4, 14, 0, 14, 26), (16, 4, 16, 0, 14, 10), (22, 4, 22, 0, 12, 0)]), (23, 2, 5319, 32600113, [(0, 4, 22, 23, 5, 22), (23, 4, 22, 0, 12, 0)]), (24, 2, 9719, 12161746, [(0, 4, 22, 24, 12, 6), (24, 4, 22, 0, 12, 0)]), (25, 2, 5319, 32600113, [(0, 4, 22, 25, 5, 6), (25, 4, 22, 0, 12, 0)]), (26, 2, 5319, 22222223, [(0, 4, 22, 26, 12, 7), (26, 4, 22, 0, 12, 0)])] && chkR1WOne 13 185 [(1, 2, 25119, 2830527, [(0, 16, 22, 1, 7, 0), (1, 16, 22, 0, 13, 0)]), (2, 2, 25119, 2209483, [(0, 16, 22, 2, 13, 1), (2, 16, 22, 0, 13, 0)]), (3, 2, 22919, 3671627, [(0, 16, 22, 3, 8, 0), (3, 16, 22, 0, 13, 0)]), (5, 2, 18519, 4543982, [(0, 16, 22, 5, 8, 1), (5, 16, 22, 0, 13, 0)]), (6, 2, 20719, 3388195, [(0, 16, 22, 6, 14, 0), (6, 16, 22, 0, 13, 0)]), (7, 2, 16319, 6765121, [(0, 16, 22, 7, 9, 0), (7, 16, 22, 0, 13, 0)]), (8, 2, 16319, 4301735, [(0, 16, 22, 8, 14, 1), (8, 16, 22, 0, 13, 0)]), (9, 2, 22919, 3671627, [(0, 16, 22, 9, 8, 8), (9, 16, 22, 0, 13, 0)]), (11, 2, 18519, 4543982, [(0, 16, 22, 11, 8, 9), (11, 16, 22, 0, 13, 0)]), (15, 2, 14119, 9699696, [(0, 16, 22, 15, 10, 0), (15, 16, 22, 0, 13, 0)]), (16, 1, 10769, 20586870, [(4, 4, 22, 0, 12, 0), (10, 10, 22, 0, 14, 2), (12, 12, 22, 0, 14, 18), (13, 13, 22, 0, 3, 0), (14, 14, 22, 0, 13, 16), (16, 16, 22, 0, 13, 0)]), (17, 2, 9719, 14090956, [(0, 16, 22, 17, 10, 1), (17, 16, 22, 0, 13, 0)]), (18, 2, 20719, 3388195, [(0, 16, 22, 18, 14, 8), (18, 16, 22, 0, 13, 0)]), (19, 2, 16319, 6765121, [(0, 16, 22, 19, 9, 8), (19, 16, 22, 0, 13, 0)]), (20, 2, 16319, 4301735, [(0, 16, 22, 20, 14, 9), (20, 16, 22, 0, 13, 0)]), (21, 2, 14119, 9699696, [(0, 16, 22, 21, 10, 8), (21, 16, 22, 0, 13, 0)]), (22, 1, 10769, 20586870, [(4, 4, 16, 0, 14, 10), (10, 10, 16, 0, 12, 8), (12, 12, 16, 0, 14, 34), (13, 13, 16, 0, 3, 8), (14, 14, 16, 0, 13, 32), (22, 16, 22, 0, 13, 0)]), (23, 2, 9719, 14090956, [(0, 16, 22, 23, 10, 9), (23, 16, 22, 0, 13, 0)]), (24, 2, 11919, 7953688, [(0, 16, 22, 24, 15, 17), (24, 16, 22, 0, 13, 0)]), (25, 2, 7519, 23640112, [(0, 16, 22, 25, 11, 2), (25, 16, 22, 0, 13, 0)]), (26, 2, 7519, 12608060, [(0, 16, 22, 26, 15, 19), (26, 16, 22, 0, 13, 0)])] && chkR1WOne 14 283 [(0, 2, 20719, 3388195, [(0, 16, 22, 6, 14, 0), (6, 16, 22, 0, 13, 0)]), (1, 2, 16319, 5257676, [(1, 16, 22, 6, 14, 0), (6, 16, 22, 1, 7, 0)]), (2, 2, 16319, 4301735, [(2, 16, 22, 6, 14, 0), (6, 16, 22, 2, 13, 1)]), (3, 2, 18519, 5337762, [(3, 16, 22, 6, 14, 0), (6, 16, 22, 3, 8, 0)]), (5, 2, 14119, 7001205, [(5, 16, 22, 6, 14, 0), (6, 16, 22, 5, 8, 1)]), (7, 2, 16319, 7665911, [(6, 16, 22, 7, 9, 0), (7, 16, 22, 6, 14, 0)]), (8, 2, 16319, 5202525, [(6, 16, 22, 8, 14, 1), (8, 16, 22, 6, 14, 0)]), (9, 2, 14119, 7001205, [(6, 16, 22, 9, 8, 8), (9, 16, 22, 6, 14, 0)]), (11, 2, 9719, 10170800, [(6, 16, 22, 11, 8, 9), (11, 16, 22, 6, 14, 0)]), (15, 2, 14119, 10740846, [(6, 16, 22, 15, 10, 0), (15, 16, 22, 6, 14, 0)]), (16, 1, 10769, 20586870, [(4, 4, 22, 6, 12, 2), (10, 10, 22, 6, 13, 2), (12, 12, 22, 6, 14, 19), (13, 13, 22, 6, 3, 2), (14, 14, 22, 6, 13, 17), (16, 16, 22, 6, 14, 0)]), (17, 2, 9719, 15603458, [(6, 16, 22, 17, 10, 1), (17, 16, 22, 6, 14, 0)]), (18, 2, 11919, 7123081, [(6, 16, 22, 18, 14, 8), (18, 16, 22, 6, 14, 0)]), (19, 2, 7519, 16637851, [(6, 16, 22, 19, 9, 8), (19, 16, 22, 6, 14, 0)]), (20, 2, 7519, 11291396, [(6, 16, 22, 20, 14, 9), (20, 16, 22, 6, 14, 0)]), (21, 2, 9719, 15603458, [(6, 16, 22, 21, 10, 8), (21, 16, 22, 6, 14, 0)]), (22, 1, 6369, 49152144, [(4, 4, 16, 6, 15, 21), (10, 10, 16, 6, 12, 12), (12, 12, 16, 6, 15, 8), (13, 13, 16, 6, 4, 8), (14, 14, 16, 6, 14, 40), (22, 16, 22, 6, 14, 0)]), (23, 2, 5319, 28510999, [(6, 16, 22, 23, 10, 9), (23, 16, 22, 6, 14, 0)]), (24, 2, 11919, 9187013, [(6, 16, 22, 24, 15, 17), (24, 16, 22, 6, 14, 0)]), (25, 2, 7519, 25595159, [(6, 16, 22, 25, 11, 2), (25, 16, 22, 6, 14, 0)]), (26, 2, 7519, 14563107, [(6, 16, 22, 26, 15, 19), (26, 16, 22, 6, 14, 0)])] && chkR1WOne 15 447 [(0, 2, 11919, 9187013, [(0, 12, 22, 18, 15, 0), (18, 12, 22, 0, 14, 18)]), (1, 2, 9719, 12701925, [(1, 12, 22, 18, 15, 0), (18, 12, 22, 1, 8, 18)]), (2, 2, 11919, 7953688, [(2, 12, 22, 18, 15, 0), (18, 12, 22, 2, 13, 18)]), (3, 2, 7519, 19909563, [(3, 12, 22, 18, 15, 0), (18, 12, 22, 3, 9, 18)]), (5, 2, 7519, 14682804, [(5, 12, 22, 18, 15, 0), (18, 12, 22, 5, 7, 18)]), (6, 2, 7519, 14563107, [(6, 12, 22, 18, 15, 0), (18, 12, 22, 6, 14, 19)]), (7, 2, 5319, 23209250, [(7, 12, 22, 18, 15, 0), (18, 12, 22, 7, 8, 19)]), (8, 2, 7519, 12608060, [(8, 12, 22, 18, 15, 0), (18, 12, 22, 8, 13, 19)]), (9, 2, 9719, 18134582, [(9, 12, 22, 18, 15, 0), (18, 12, 22, 9, 10, 18)]), (11, 2, 9719, 12701925, [(11, 12, 22, 18, 15, 0), (18, 12, 22, 11, 8, 28)]), (12, 1, 6369, 49152144, [(4, 4, 22, 18, 12, 4), (10, 10, 22, 18, 15, 16), (12, 12, 22, 18, 15, 0), (13, 13, 22, 18, 4, 0), (14, 14, 22, 18, 14, 24), (16, 16, 22, 18, 14, 8)]), (15, 2, 5319, 33135928, [(15, 12, 22, 18, 15, 0), (18, 12, 22, 15, 10, 19)]), (17, 2, 5319, 23209250, [(17, 12, 22, 18, 15, 0), (18, 12, 22, 17, 8, 29)]), (19, 2, 9719, 18134582, [(18, 12, 22, 19, 10, 28), (19, 12, 22, 18, 15, 0)]), (20, 2, 11919, 9187013, [(18, 12, 22, 20, 14, 28), (20, 12, 22, 18, 15, 0)]), (21, 2, 7519, 28866871, [(18, 12, 22, 21, 11, 16), (21, 12, 22, 18, 15, 0)]), (22, 1, 6369, 49152144, [(4, 4, 12, 18, 14, 22), (10, 10, 12, 18, 15, 14), (13, 12, 13, 18, 4, 30), (14, 12, 14, 18, 12, 26), (16, 12, 16, 18, 14, 35), (22, 12, 22, 18, 15, 0)]), (23, 2, 7519, 19909563, [(18, 12, 22, 23, 9, 28), (23, 12, 22, 18, 15, 0)]), (24, 2, 7519, 17834819, [(18, 12, 22, 24, 15, 2), (24, 12, 22, 18, 15, 0)]), (25, 2, 5319, 33135928, [(18, 12, 22, 25, 10, 29), (25, 12, 22, 18, 15, 0)]), (26, 2, 7519, 14563107, [(18, 12, 22, 26, 14, 29), (26, 12, 22, 18, 15, 0)])]
def checkRho_0 : Bool := chkRhoRep 0 [(36, 4), (37, 12), (27, 28), (11, 0), (27, 24), (16, 8), (65, 0)] [(0, 2, 23, 0, 20719, [(-3805203 : Int), (-3805203 : Int), (-909311 : Int), 79473430, (-1633284 : Int), (-909311 : Int), (-32764130 : Int)]), (2, 2, 23, 1, 20719, [(-3805203 : Int), (-3805203 : Int), (-1633284 : Int), 79473430, (-909311 : Int), (-909311 : Int), (-32764130 : Int)]), (3, 2, 9, 0, 16319, [0, (-3676696 : Int), 3676695, 0, (-919174 : Int), 919173, 0]), (5, 2, 9, 1, 16319, [0, (-3676696 : Int), (-919174 : Int), 0, 3676695, 919173, 0]), (6, 2, 17, 16, 16319, [(-4831179 : Int), (-5750353 : Int), (-1154483 : Int), 100901403, (-2073657 : Int), (-235309 : Int), (-41598138 : Int)]), (7, 2, 5, 16, 14119, [0, (-5311991 : Int), 0, 0, 0, 5311990, 0]), (8, 2, 17, 18, 16319, [(-4831179 : Int), (-5750353 : Int), (-2073657 : Int), 100901403, (-1154483 : Int), (-235309 : Int), (-41598138 : Int)]), (9, 2, 10, 0, 14119, [(-7734259 : Int), (-7734259 : Int), (-3484667 : Int), (-6512501 : Int), (-3484667 : Int), (-2422268 : Int), 120815921]), (11, 2, 10, 1, 14119, [(-7734259 : Int), (-7734259 : Int), (-3484667 : Int), (-6512501 : Int), (-3484667 : Int), (-2422268 : Int), 120815921]), (13, 1, 2, 0, 8569, [1076555023, 950519313, 413117049, 453378457, 413117049, 236316956, (-18949118918 : Int)]), (15, 2, 2, 17, 9719, [(-12223480 : Int), (-12223480 : Int), (-6050006 : Int), (-10332854 : Int), (-6050006 : Int), (-4506637 : Int), 174524127]), (17, 2, 2, 19, 9719, [(-12223480 : Int), (-12223480 : Int), (-6050006 : Int), (-10332854 : Int), (-6050006 : Int), (-4506637 : Int), 174524127]), (18, 2, 18, 0, 11919, [(-12514473 : Int), (-16289958 : Int), (-11255978 : Int), 141456078, (-7480494 : Int), (-6221999 : Int), 157382330]), (19, 2, 6, 0, 9719, [(-24953185 : Int), (-54277190 : Int), (-24953185 : Int), (-36003705 : Int), (-24953185 : Int), (-18779710 : Int), 722037246]), (20, 2, 18, 1, 11919, [(-12514473 : Int), (-16289958 : Int), (-7480494 : Int), 141456078, (-11255978 : Int), (-6221999 : Int), 157382330]), (21, 2, 3, 16, 7519, [(-36084586 : Int), (-44064371 : Int), (-66008778 : Int), (-49919538 : Int), (-30099748 : Int), (-34089640 : Int), 929469344]), (22, 1, 0, 0, 6369, [(-1453132360 : Int), (-1453132360 : Int), (-605275554 : Int), 27767310409, (-605275554 : Int), (-343853039 : Int), (-343853039 : Int)]), (23, 2, 3, 18, 7519, [(-36084586 : Int), (-44064371 : Int), (-30099748 : Int), (-49919538 : Int), (-66008778 : Int), (-34089640 : Int), 929469344]), (24, 2, 13, 17, 7519, [(-23412688 : Int), (-23412688 : Int), (-21417742 : Int), 221077935, (-15432904 : Int), (-19422796 : Int), 245905040]), (25, 2, 0, 2, 5319, [(-60394812 : Int), (-63214891 : Int), (-60394812 : Int), (-78852228 : Int), (-60394812 : Int), (-99875917 : Int), 1304523406]), (26, 2, 13, 19, 7519, [(-23412688 : Int), (-23412688 : Int), (-15432904 : Int), 221077935, (-21417742 : Int), (-19422796 : Int), 245905040])] && chkRhoRep 1 [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)] [(0, 2, 24, 0, 18519, [(-1224689 : Int), (-1224689 : Int), (-1224689 : Int), (-93513689 : Int), (-414710 : Int), (-414710 : Int), 129181921]), (1, 2, 10, 0, 14119, [(-7734259 : Int), (-7734259 : Int), (-3484667 : Int), (-6512501 : Int), (-3484667 : Int), (-2422268 : Int), 120815921]), (2, 2, 19, 0, 14119, [(-1878320 : Int), (-1878320 : Int), (-815922 : Int), (-122896098 : Int), (-1878320 : Int), (-815922 : Int), 169167788]), (3, 2, 10, 16, 14119, [(-7734259 : Int), (-3484667 : Int), (-7734259 : Int), (-6512501 : Int), (-2422268 : Int), (-3484667 : Int), 120815921]), (5, 2, 2, 0, 9719, [(-12223480 : Int), (-6050006 : Int), (-4506637 : Int), (-10332854 : Int), (-12223480 : Int), (-6050006 : Int), 174524127]), (6, 2, 19, 16, 14119, [(-1878320 : Int), (-815922 : Int), (-1878320 : Int), (-122896098 : Int), (-815922 : Int), (-1878320 : Int), 169167788]), (7, 2, 2, 16, 9719, [(-12223480 : Int), (-4506637 : Int), (-6050006 : Int), (-10332854 : Int), (-6050006 : Int), (-12223480 : Int), 174524127]), (8, 2, 14, 0, 9719, [(-3123779 : Int), (-1580410 : Int), (-1580410 : Int), (-178882602 : Int), (-3123779 : Int), (-3123779 : Int), 245358575]), (11, 2, 7, 0, 9719, [0, 0, 0, 0, 0, 0, 0]), (13, 1, 3, 0, 6369, [(-631182290 : Int), (-1471973623 : Int), (-1471973623 : Int), (-664154499 : Int), (-315591145 : Int), (-315591145 : Int), 27256241168]), (15, 2, 7, 16, 9719, [0, 0, 0, 0, 0, 0, 0]), (17, 2, 1, 1, 5319, [0, 0, 0, 0, 0, 0, 0]), (18, 2, 25, 0, 14119, [2694241, 5881436, 5881436, (-126047171 : Int), 2694241, 2694241, (-12179333 : Int)]), (19, 2, 11, 0, 9719, [12927255, 42251260, 19100730, 25845251, 19100730, 14470624, (-547315568 : Int)]), (20, 2, 20, 1, 9719, [4901738, 9531844, 4901738, (-182239428 : Int), 9531844, 4901738, (-16705423 : Int)]), (21, 2, 11, 16, 9719, [12927255, 19100730, 42251260, 25845251, 14470624, 19100730, (-547315568 : Int)]), (22, 1, 0, 32, 6369, [605275553, 1453132359, 1453132359, (-27767310410 : Int), 343853038, 343853038, 605275553]), (23, 2, 4, 18, 5319, [34450084, 45730400, 37270163, 56785109, 88031584, 45730400, (-989238579 : Int)]), (24, 2, 20, 17, 9719, [4901738, 4901738, 9531844, (-182239428 : Int), 4901738, 9531844, (-16705423 : Int)]), (25, 2, 4, 2, 5319, [34450084, 37270163, 45730400, 56785109, 45730400, 88031584, (-989238579 : Int)]), (26, 2, 15, 3, 5319, [12205301, 12205301, 12205301, (-330124084 : Int), 20665538, 20665538, (-27275804 : Int)])] && chkRhoRep 2 [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)] [(0, 2, 21, 0, 11919, [(-11477473 : Int), (-35388875 : Int), (-16511453 : Int), (-165517242 : Int), (-15252958 : Int), (-11477473 : Int), 647973823]), (1, 2, 6, 0, 9719, [(-24953185 : Int), (-54277190 : Int), (-24953185 : Int), (-36003705 : Int), (-24953185 : Int), (-18779710 : Int), 722037246]), (2, 2, 21, 1, 11919, [(-11477473 : Int), (-35388875 : Int), (-15252958 : Int), (-165517242 : Int), (-16511453 : Int), (-11477473 : Int), 647973823]), (3, 2, 3, 0, 7519, [(-36084586 : Int), (-66008778 : Int), (-44064371 : Int), (-49919538 : Int), (-34089640 : Int), (-30099748 : Int), 929469344]), (5, 2, 3, 1, 7519, [(-36084586 : Int), (-66008778 : Int), (-34089640 : Int), (-49919538 : Int), (-44064371 : Int), (-30099748 : Int), 929469344]), (6, 2, 16, 0, 7519, [(-23556324 : Int), (-59465355 : Int), (-31536109 : Int), (-267109324 : Int), (-29541163 : Int), (-25551271 : Int), 1021795451]), (7, 2, 0, 0, 5319, [(-60394812 : Int), (-99875917 : Int), (-60394812 : Int), (-78852228 : Int), (-60394812 : Int), (-63214891 : Int), 1304523406]), (8, 2, 16, 1, 7519, [(-23556324 : Int), (-59465355 : Int), (-29541163 : Int), (-267109324 : Int), (-31536109 : Int), (-25551271 : Int), 1021795451]), (9, 2, 11, 0, 9719, [(-12927256 : Int), (-42251261 : Int), (-19100731 : Int), (-25845252 : Int), (-19100731 : Int), (-14470625 : Int), 547315567]), (11, 2, 11, 1, 9719, [(-12927256 : Int), (-42251261 : Int), (-19100731 : Int), (-25845252 : Int), (-19100731 : Int), (-14470625 : Int), 547315567]), (13, 1, 4, 0, 4169, [(-467738067 : Int), (-3004317583 : Int), (-1036219717 : Int), (-1273686736 : Int), (-1036219717 : Int), (-525305829 : Int), 49868073878]), (15, 2, 4, 0, 5319, [(-34450085 : Int), (-88031585 : Int), (-45730401 : Int), (-56785110 : Int), (-45730401 : Int), (-37270164 : Int), 989238578]), (17, 2, 4, 1, 5319, [(-34450085 : Int), (-88031585 : Int), (-45730401 : Int), (-56785110 : Int), (-45730401 : Int), (-37270164 : Int), 989238578]), (18, 2, 26, 0, 11919, [(-5577650 : Int), (-25713567 : Int), (-6836144 : Int), (-168823308 : Int), (-10611629 : Int), (-6836144 : Int), 433637050]), (20, 2, 26, 1, 11919, [(-5577650 : Int), (-25713567 : Int), (-10611629 : Int), (-168823308 : Int), (-6836144 : Int), (-6836144 : Int), 433637050]), (21, 2, 12, 0, 7519, [0, (-29924193 : Int), 29924192, 0, (-5984839 : Int), 5984838, 0]), (22, 1, 0, 4, 6369, [343853038, 1453132359, 605275553, (-27767310410 : Int), 605275553, 343853038, 1453132359]), (23, 2, 12, 1, 7519, [0, (-29924193 : Int), (-5984839 : Int), 0, 29924192, 5984838, 0]), (24, 2, 22, 16, 7519, [(-11650486 : Int), (-49554463 : Int), (-13645432 : Int), (-270095758 : Int), (-19630270 : Int), (-7660594 : Int), 684585716]), (25, 2, 8, 20, 5319, [0, (-50761422 : Int), 0, 0, 0, 50761421, 0]), (26, 2, 22, 18, 7519, [(-11650486 : Int), (-49554463 : Int), (-19630270 : Int), (-270095758 : Int), (-13645432 : Int), (-7660594 : Int), 684585716])] && chkRhoRep 3 [(56, 4), (57, 12), (57, 28), (14, 0), (47, 24), (47, 8), (79, 0)] [(1, 2, 23, 0, 20719, [3805202, 3805202, 909310, (-79473431 : Int), 1633283, 909310, 32764129]), (2, 2, 31, 0, 20719, [0, 0, (-723974 : Int), 0, 723973, 0, 0]), (3, 2, 23, 16, 20719, [3805202, 909310, 3805202, (-79473431 : Int), 909310, 1633283, 32764129]), (5, 2, 17, 1, 16319, [4831178, 1154482, 235308, (-100901404 : Int), 5750352, 2073656, 41598137]), (6, 2, 31, 16, 20719, [0, (-723974 : Int), 0, 0, 0, 723973, 0]), (7, 2, 17, 17, 16319, [4831178, 235308, 1154482, (-100901404 : Int), 2073656, 5750352, 41598137]), (8, 2, 28, 1, 16319, [0, (-919174 : Int), (-919174 : Int), 0, 919173, 919173, 0]), (9, 2, 24, 0, 18519, [(-1224689 : Int), (-1224689 : Int), (-1224689 : Int), (-93513689 : Int), (-414710 : Int), (-414710 : Int), 129181921]), (11, 2, 19, 1, 14119, [(-1878320 : Int), (-1878320 : Int), (-1878320 : Int), (-122896098 : Int), (-815922 : Int), (-815922 : Int), 169167788]), (13, 1, 5, 0, 10769, [391401244, 366329278, 366329278, 238183675, 142074473, 142074473, (-14721422602 : Int)]), (15, 2, 19, 17, 14119, [(-1878320 : Int), (-1878320 : Int), (-1878320 : Int), (-122896098 : Int), (-815922 : Int), (-815922 : Int), 169167788]), (17, 2, 14, 3, 9719, [(-3123779 : Int), (-3123779 : Int), (-3123779 : Int), (-178882602 : Int), (-1580410 : Int), (-1580410 : Int), 245358575]), (18, 2, 32, 0, 16319, [(-3367854 : Int), (-6125376 : Int), (-6125376 : Int), 3245603, (-2448680 : Int), (-2448680 : Int), 157487591]), (19, 2, 21, 0, 11919, [(-11477473 : Int), (-35388875 : Int), (-16511453 : Int), (-165517242 : Int), (-15252958 : Int), (-11477473 : Int), 647973823]), (20, 2, 29, 1, 11919, [(-5416562 : Int), (-9192047 : Int), (-5416562 : Int), 3732695, (-7933552 : Int), (-4158067 : Int), 214820035]), (21, 2, 21, 16, 11919, [(-11477473 : Int), (-16511453 : Int), (-35388875 : Int), (-165517242 : Int), (-11477473 : Int), (-15252958 : Int), 647973823]), (22, 1, 1, 0, 8569, [(-481386393 : Int), (-481386393 : Int), (-481386393 : Int), 19379740926, (-182051582 : Int), (-182051582 : Int), (-182051582 : Int)]), (23, 2, 16, 18, 7519, [(-23556324 : Int), (-31536109 : Int), (-25551271 : Int), (-267109324 : Int), (-59465355 : Int), (-29541163 : Int), 1021795451]), (24, 2, 29, 17, 11919, [(-5416562 : Int), (-5416562 : Int), (-9192047 : Int), 3732695, (-4158067 : Int), (-7933552 : Int), 214820035]), (25, 2, 16, 2, 7519, [(-23556324 : Int), (-25551271 : Int), (-31536109 : Int), (-267109324 : Int), (-29541163 : Int), (-59465355 : Int), 1021795451]), (26, 2, 27, 3, 7519, [(-11139780 : Int), (-11139780 : Int), (-11139780 : Int), 3662721, (-15129672 : Int), (-15129672 : Int), 337975794])]
def checkRho_1 : Bool := chkRhoRep 4 [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)] [(0, 2, 32, 0, 16319, [(-3367854 : Int), (-6125376 : Int), (-6125376 : Int), 3245603, (-2448680 : Int), (-2448680 : Int), 157487591]), (1, 2, 18, 0, 11919, [(-12514473 : Int), (-16289958 : Int), (-11255978 : Int), 141456078, (-7480494 : Int), (-6221999 : Int), 157382330]), (2, 2, 29, 0, 11919, [(-5416562 : Int), (-9192047 : Int), (-7933552 : Int), 3732695, (-5416562 : Int), (-4158067 : Int), 214820035]), (3, 2, 18, 16, 11919, [(-12514473 : Int), (-11255978 : Int), (-16289958 : Int), 141456078, (-6221999 : Int), (-7480494 : Int), 157382330]), (5, 2, 13, 0, 7519, [(-23412688 : Int), (-21417742 : Int), (-19422796 : Int), 221077935, (-23412688 : Int), (-15432904 : Int), 245905040]), (6, 2, 29, 16, 11919, [(-5416562 : Int), (-7933552 : Int), (-9192047 : Int), 3732695, (-4158067 : Int), (-5416562 : Int), 214820035]), (7, 2, 13, 16, 7519, [(-23412688 : Int), (-19422796 : Int), (-21417742 : Int), 221077935, (-15432904 : Int), (-23412688 : Int), 245905040]), (8, 2, 27, 0, 7519, [(-11139780 : Int), (-15129672 : Int), (-15129672 : Int), 3662721, (-11139780 : Int), (-11139780 : Int), 337975794]), (9, 2, 25, 0, 14119, [(-2694242 : Int), (-5881437 : Int), (-5881437 : Int), 126047170, (-2694242 : Int), (-2694242 : Int), 12179332]), (11, 2, 20, 0, 9719, [(-4901739 : Int), (-9531845 : Int), (-9531845 : Int), 182239427, (-4901739 : Int), (-4901739 : Int), 16705422]), (13, 1, 6, 0, 6369, [(-195478098 : Int), (-690061235 : Int), (-690061235 : Int), (-438059350 : Int), (-209609044 : Int), (-209609044 : Int), 27479981158]), (15, 2, 20, 16, 9719, [(-4901739 : Int), (-9531845 : Int), (-9531845 : Int), 182239427, (-4901739 : Int), (-4901739 : Int), 16705422]), (17, 2, 15, 0, 5319, [(-12205302 : Int), (-20665539 : Int), (-20665539 : Int), 330124083, (-12205302 : Int), (-12205302 : Int), 27275803]), (19, 2, 26, 0, 11919, [5577649, 25713566, 6836143, 168823307, 10611628, 6836143, (-433637051 : Int)]), (20, 2, 33, 0, 11919, [0, 0, (-3775485 : Int), 0, 3775484, 0, 0]), (21, 2, 26, 16, 11919, [5577649, 6836143, 25713566, 168823307, 6836143, 10611628, (-433637051 : Int)]), (22, 1, 1, 4, 8569, [182051581, 481386392, 481386392, (-19379740927 : Int), 182051581, 182051581, 481386392]), (23, 2, 22, 1, 7519, [11650485, 13645431, 7660593, 270095757, 49554462, 19630269, (-684585717 : Int)]), (24, 2, 33, 16, 11919, [0, (-3775485 : Int), 0, 0, 0, 3775484, 0]), (25, 2, 22, 17, 7519, [11650485, 7660593, 13645431, 270095757, 19630269, 49554462, (-684585717 : Int)]), (26, 2, 30, 5, 7519, [0, (-5984839 : Int), (-5984839 : Int), 0, 5984838, 5984838, 0])] && chkRhoRep 5 [(75, 4), (40, 12), (30, 28), (0, 0), (30, 24), (20, 8), (66, 0)] [(0, 2, 70, 0, 14119, [(-389169205 : Int), 30478079, 10292513, 13145052, 13479708, 8167717, 38977264]), (2, 2, 70, 1, 14119, [(-389169205 : Int), 30478079, 13479708, 13145052, 10292513, 8167717, 38977264]), (3, 2, 41, 0, 9719, [0, 29324004, (-29324005 : Int), 0, 7716843, (-7716844 : Int), 0]), (4, 1, 2, 0, 8569, [(-1076555024 : Int), (-950519314 : Int), (-413117050 : Int), (-453378458 : Int), (-413117050 : Int), (-236316957 : Int), 18949118917]), (5, 2, 41, 1, 9719, [0, 29324004, 7716843, 0, (-29324005 : Int), (-7716844 : Int), 0]), (6, 2, 67, 16, 9719, [(-563181398 : Int), 51079329, 17125218, 21014507, 21755324, 9408375, 58796172]), (7, 2, 38, 16, 7519, [0, 47878707, 0, 0, 0, (-47878708 : Int), 0]), (8, 2, 67, 18, 9719, [(-563181398 : Int), 51079329, 21755324, 21014507, 17125218, 9408375, 58796172]), (9, 2, 42, 0, 9719, [(-580837535 : Int), 58117090, 28793085, 30675995, 28793085, 21076242, (-245926536 : Int)]), (11, 2, 42, 1, 9719, [(-580837535 : Int), 58117090, 28793085, 30675995, 28793085, 21076242, (-245926536 : Int)]), (15, 2, 36, 17, 5319, [(-1048685844 : Int), 118826847, 65245346, 67205301, 65245346, 51144952, (-436728709 : Int)]), (17, 2, 36, 19, 5319, [(-1048685844 : Int), 118826847, 65245346, 67205301, 65245346, 51144952, (-436728709 : Int)]), (18, 2, 68, 0, 9719, [(-887338204 : Int), 68006996, 38682992, 38767877, 34052886, 26336042, (-265360634 : Int)]), (19, 2, 39, 0, 7519, [(-1066625882 : Int), 152286208, 76478255, 81106530, 76478255, 56528793, (-1066625882 : Int)]), (20, 2, 68, 1, 9719, [(-887338204 : Int), 68006996, 34052886, 38767877, 38682992, 26336042, (-265360634 : Int)]), (21, 2, 37, 4, 5319, [(-1496965596 : Int), 172521150, 172521150, 124213197, 104839255, 104839255, (-1496965596 : Int)]), (22, 1, 4, 4, 4169, [(-49868073879 : Int), 3004317582, 1036219716, 1273686735, 1036219716, 525305828, 467738066]), (23, 2, 37, 5, 5319, [(-1496965596 : Int), 172521150, 104839255, 124213197, 172521150, 104839255, (-1496965596 : Int)]), (24, 2, 65, 17, 5319, [(-1608730965 : Int), 128437676, 83316412, 81990975, 74856175, 69216018, (-472239143 : Int)]), (25, 2, 34, 2, 3119, [(-2520846426 : Int), 302173773, 234844501, 240086566, 234844501, 302173773, (-2520846426 : Int)]), (26, 2, 65, 19, 5319, [(-1608730965 : Int), 128437676, 74856175, 81990975, 83316412, 69216018, (-472239143 : Int)])] && chkRhoRep 6 [(71, 4), (41, 36), (41, 44), (1, 0), (21, 24), (21, 8), (71, 0)] [(0, 2, 71, 0, 14119, [12697783, (-7487783 : Int), (-7487783 : Int), (-6170409 : Int), (-4300588 : Int), (-4300588 : Int), 210303845]), (1, 2, 42, 0, 9719, [580837534, (-58117091 : Int), (-28793086 : Int), (-30675996 : Int), (-28793086 : Int), (-21076243 : Int), 245926535]), (2, 2, 69, 0, 9719, [17063483, (-12260521 : Int), (-7630415 : Int), (-10184690 : Int), (-12260521 : Int), (-7630415 : Int), 304130054]), (3, 2, 42, 16, 9719, [580837534, (-28793086 : Int), (-58117091 : Int), (-30675996 : Int), (-21076243 : Int), (-28793086 : Int), 245926535]), (4, 1, 3, 0, 6369, [(-631182290 : Int), (-1471973623 : Int), (-1471973623 : Int), (-664154499 : Int), (-315591145 : Int), (-315591145 : Int), 27256241168]), (5, 2, 36, 0, 5319, [1048685843, (-65245347 : Int), (-51144953 : Int), (-67205302 : Int), (-118826848 : Int), (-65245347 : Int), 436728708]), (6, 2, 69, 16, 9719, [17063483, (-7630415 : Int), (-12260521 : Int), (-10184690 : Int), (-7630415 : Int), (-12260521 : Int), 304130054]), (7, 2, 36, 16, 5319, [1048685843, (-51144953 : Int), (-65245347 : Int), (-67205302 : Int), (-65245347 : Int), (-118826848 : Int), 436728708]), (8, 2, 66, 0, 5319, [27208121, (-17913142 : Int), (-17913142 : Int), (-22115060 : Int), (-26373379 : Int), (-26373379 : Int), 551742808]), (11, 2, 40, 0, 7519, [0, 0, 0, 0, 0, 0, 0]), (15, 2, 40, 16, 7519, [0, 0, 0, 0, 0, 0, 0]), (17, 2, 35, 1, 3119, [0, 0, 0, 0, 0, 0, 0]), (18, 2, 71, 4, 14119, [(-210303846 : Int), 7487782, 7487782, 6170408, 4300587, 4300587, (-12697784 : Int)]), (19, 2, 42, 4, 9719, [(-245926536 : Int), 58117090, 28793085, 30675995, 28793085, 21076242, (-580837535 : Int)]), (20, 2, 69, 4, 9719, [(-304130055 : Int), 12260520, 7630414, 10184689, 12260520, 7630414, (-17063484 : Int)]), (21, 2, 42, 20, 9719, [(-245926536 : Int), 28793085, 58117090, 30675995, 21076242, 28793085, (-580837535 : Int)]), (22, 1, 3, 4, 6369, [(-27256241169 : Int), 1471973622, 1471973622, 664154498, 315591144, 315591144, 631182289]), (23, 2, 36, 4, 5319, [(-436728709 : Int), 65245346, 51144952, 67205301, 118826847, 65245346, (-1048685844 : Int)]), (24, 2, 69, 20, 9719, [(-304130055 : Int), 7630414, 12260520, 10184689, 7630414, 12260520, (-17063484 : Int)]), (25, 2, 36, 20, 5319, [(-436728709 : Int), 51144952, 65245346, 67205301, 65245346, 118826847, (-1048685844 : Int)]), (26, 2, 66, 4, 5319, [(-551742809 : Int), 17913141, 17913141, 22115059, 26373378, 26373378, (-27208122 : Int)])] && chkRhoRep 7 [(42, 4), (42, 12), (31, 28), (2, 0), (31, 24), (67, 8), (67, 0)] [(0, 2, 91, 0, 25119, [597157, (-597158 : Int), 0, 0, 0, 26872088, (-26872089 : Int)]), (2, 2, 91, 1, 25119, [597157, (-597158 : Int), 0, 0, 0, 26872088, (-26872089 : Int)]), (3, 2, 58, 0, 18519, [6706625, 2656730, 5896646, 3345213, 2656730, (-88060911 : Int), (-7872996 : Int)]), (5, 2, 58, 1, 18519, [6706625, 2656730, 2656730, 3345213, 5896646, (-88060911 : Int), (-7872996 : Int)]), (6, 2, 79, 0, 16319, [7066609, 3389913, 7066609, 4938721, 4309087, (-108749311 : Int), (-60033091 : Int)]), (7, 2, 53, 0, 14119, [37362419, 12927261, 18239252, 19471633, 18239252, (-459839933 : Int), (-21069481 : Int)]), (8, 2, 79, 1, 16319, [7066609, 3389913, 4309087, 4938721, 7066609, (-108749311 : Int), (-60033091 : Int)]), (9, 2, 58, 8, 18519, [(-2656731 : Int), (-6706626 : Int), (-5896647 : Int), (-3345214 : Int), (-2656731 : Int), 7872995, 88060910]), (11, 2, 58, 9, 18519, [(-2656731 : Int), (-6706626 : Int), (-2656731 : Int), (-3345214 : Int), (-5896647 : Int), 7872995, 88060910]), (15, 2, 47, 0, 9719, [23409815, 17236341, 46560345, 25200123, 18779709, (-734384196 : Int), 163856363]), (16, 1, 2, 0, 8569, [1076555023, 950519313, 413117049, 453378457, 413117049, 236316956, (-18949118918 : Int)]), (17, 2, 47, 1, 9719, [23409815, 17236341, 18779709, 25200123, 46560345, (-734384196 : Int), 163856363]), (18, 2, 79, 8, 16319, [(-3389914 : Int), (-7066610 : Int), (-7066610 : Int), (-4938722 : Int), (-4309088 : Int), 60033090, 108749310]), (19, 2, 53, 8, 14119, [(-12927262 : Int), (-37362420 : Int), (-18239253 : Int), (-19471634 : Int), (-18239253 : Int), 21069480, 459839932]), (20, 2, 79, 9, 16319, [(-3389914 : Int), (-7066610 : Int), (-4309088 : Int), (-4938722 : Int), (-7066610 : Int), 60033090, 108749310]), (21, 2, 47, 8, 9719, [(-17236342 : Int), (-23409816 : Int), (-46560346 : Int), (-25200124 : Int), (-18779710 : Int), (-163856364 : Int), 734384195]), (22, 1, 2, 8, 8569, [(-950519314 : Int), (-1076555024 : Int), (-413117050 : Int), (-453378458 : Int), (-413117050 : Int), 18949118917, (-236316957 : Int)]), (23, 2, 47, 9, 9719, [(-17236342 : Int), (-23409816 : Int), (-18779710 : Int), (-25200124 : Int), (-46560346 : Int), (-163856364 : Int), 734384195]), (24, 2, 72, 17, 7519, [0, 0, 0, 0, 0, (-243383429 : Int), 243383428]), (25, 2, 43, 2, 5319, [0, 0, 0, 0, 0, (-1567963903 : Int), 1567963902]), (26, 2, 72, 19, 7519, [0, 0, 0, 0, 0, (-243383429 : Int), 243383428])]
def checkRho_2 : Bool := chkRhoRep 8 [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)] [(0, 2, 92, 0, 22919, [(-4429513 : Int), (-2466077 : Int), (-4429513 : Int), (-2407174 : Int), (-1811598 : Int), 100941576, (-22754920 : Int)]), (1, 2, 58, 0, 18519, [(-6706626 : Int), (-2656731 : Int), (-5896647 : Int), (-3345214 : Int), (-2656731 : Int), 88060910, 7872995]), (2, 2, 80, 0, 18519, [(-5689293 : Int), (-3259356 : Int), (-5689293 : Int), (-3162158 : Int), (-2449377 : Int), 124717317, (-28368703 : Int)]), (5, 2, 54, 0, 14119, [0, 0, (-4249593 : Int), 0, 4249592, 0, 0]), (6, 2, 93, 0, 18519, [(-583185 : Int), 226794, 226794, 915276, 1036773, (-7872996 : Int), (-45132027 : Int)]), (7, 2, 59, 0, 14119, [28021814, 8898647, 9961045, 14603725, 14210638, (-344879950 : Int), (-11286919 : Int)]), (8, 2, 81, 1, 14119, [(-84992 : Int), 977406, (-2209789 : Int), 1800764, 5226999, (-9646576 : Int), (-58516893 : Int)]), (9, 2, 60, 0, 16319, [(-10625652 : Int), (-10625652 : Int), (-13383173 : Int), (-7592377 : Int), (-6029782 : Int), 108866964, 108866964]), (11, 2, 46, 1, 11919, [(-16159074 : Int), (-16159074 : Int), (-14900579 : Int), (-11817267 : Int), (-14900579 : Int), 147445255, 147445255]), (15, 2, 61, 0, 11919, [6413289, 7671784, 26549207, 13360181, 8930279, (-464263781 : Int), 143589227]), (16, 1, 2, 16, 8569, [1076555023, 413117049, 950519313, 453378457, 236316956, 413117049, (-18949118918 : Int)]), (17, 2, 49, 1, 7519, [16550073, 18545019, 12560180, 26814071, 56448995, (-729559782 : Int), 233999202]), (18, 2, 83, 8, 14119, [(-12442808 : Int), (-11380410 : Int), (-15630003 : Int), (-9855868 : Int), (-8193215 : Int), 185163255, 136292938]), (19, 2, 48, 8, 9719, [(-35509827 : Int), (-63290462 : Int), (-41683301 : Int), (-38148987 : Int), (-35509827 : Int), 194452104, 679069863]), (20, 2, 73, 8, 9719, [(-21236753 : Int), (-19693385 : Int), (-21236753 : Int), (-17108242 : Int), (-19693385 : Int), 265829817, 194834859]), (21, 2, 55, 8, 9719, [(-28039922 : Int), (-26496554 : Int), (-55820558 : Int), (-29830230 : Int), (-21866448 : Int), 5914188, 751361251]), (22, 1, 3, 8, 6369, [(-1471973623 : Int), (-631182290 : Int), (-1471973623 : Int), (-664154499 : Int), (-315591145 : Int), 27256241168, (-315591145 : Int)]), (23, 2, 45, 9, 5319, [(-66034969 : Int), (-63214891 : Int), (-66034969 : Int), (-67571913 : Int), (-105516075 : Int), (-3993232 : Int), 1358104906]), (24, 2, 84, 17, 9719, [(-11988888 : Int), (-4272045 : Int), (-10445520 : Int), (-5676510 : Int), (-4272045 : Int), (-19705732 : Int), 204082724]), (25, 2, 50, 2, 5319, [(-19379583 : Int), (-5279188 : Int), (-16559504 : Int), (-8141568 : Int), (-5279188 : Int), (-1257394248 : Int), 1599345741]), (26, 2, 74, 19, 5319, [(-23711224 : Int), (-9610830 : Int), (-20891145 : Int), (-11965596 : Int), (-9610830 : Int), (-37811619 : Int), 371099830])] && chkRhoRep 9 [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)] [(0, 2, 82, 0, 16319, [29759176, 10456523, 14133218, 15392487, 14133218, (-440857896 : Int), 21486610]), (1, 2, 53, 0, 14119, [37362419, 12927261, 18239252, 19471633, 18239252, (-459839933 : Int), (-21069481 : Int)]), (2, 2, 82, 1, 16319, [29759176, 10456523, 14133218, 15392487, 14133218, (-440857896 : Int), 21486610]), (3, 2, 59, 0, 14119, [28021814, 8898647, 9961045, 14603725, 14210638, (-344879950 : Int), (-11286919 : Int)]), (5, 2, 59, 1, 14119, [28021814, 8898647, 14210638, 14603725, 9961045, (-344879950 : Int), (-11286919 : Int)]), (6, 2, 94, 0, 16319, [23611740, 6147435, 7066609, 10453765, 9824131, (-290745757 : Int), 40156872]), (8, 2, 94, 1, 16319, [23611740, 6147435, 9824131, 10453765, 7066609, (-290745757 : Int), 40156872]), (9, 2, 48, 0, 9719, [63290461, 35509826, 41683300, 38148986, 35509826, (-679069864 : Int), (-194452105 : Int)]), (11, 2, 48, 1, 9719, [63290461, 35509826, 35509826, 38148986, 41683300, (-679069864 : Int), (-194452105 : Int)]), (15, 2, 62, 0, 9719, [32842885, 3518880, (-18088281 : Int), 4830743, 9692355, 68340364, (-192488940 : Int)]), (16, 1, 2, 2, 8569, [(-1076555024 : Int), (-236316957 : Int), (-413117050 : Int), (-453378458 : Int), (-413117050 : Int), (-950519314 : Int), 18949118917]), (17, 2, 62, 1, 9719, [32842885, 3518880, 9692355, 4830743, (-18088281 : Int), 68340364, (-192488940 : Int)]), (18, 2, 75, 0, 7519, [82878042, 44974065, 54948796, 52016225, 48963957, (-988408033 : Int), (-270227424 : Int)]), (19, 2, 44, 0, 5319, [163090806, 163090806, 126429780, 129503666, 126429780, (-1246948675 : Int), (-1246948675 : Int)]), (20, 2, 75, 1, 7519, [82878042, 44974065, 48963957, 52016225, 54948796, (-988408033 : Int), (-270227424 : Int)]), (21, 2, 51, 8, 5319, [141861252, 88279751, 144681331, 107611393, 93919909, (-910028201 : Int), (-1386621546 : Int)]), (22, 1, 4, 8, 4169, [3004317582, 467738066, 1036219716, 1273686735, 1036219716, (-49868073879 : Int), 525305828]), (23, 2, 51, 9, 5319, [141861252, 88279751, 93919909, 107611393, 144681331, (-910028201 : Int), (-1386621546 : Int)]), (24, 2, 85, 17, 7519, [69392206, 23508445, 33483175, 35887086, 33483175, (-620859157 : Int), (-283713260 : Int)]), (25, 2, 56, 2, 5319, [99176536, 34314720, 48415115, 51686407, 48415115, 347343485, (-1623891709 : Int)]), (26, 2, 85, 19, 7519, [69392206, 23508445, 33483175, 35887086, 33483175, (-620859157 : Int), (-283713260 : Int)])] && chkRhoRep 10 [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)] [(0, 2, 86, 0, 14119, [12060344, 9935547, 29058715, 14705715, 9935547, (-556322686 : Int), 157608895]), (1, 2, 47, 0, 9719, [23409815, 17236341, 46560345, 25200123, 18779709, (-734384196 : Int), 163856363]), (2, 2, 76, 0, 9719, [21273793, 18187056, 45967692, 24676921, 18187056, (-804428440 : Int), 232715299]), (3, 2, 61, 0, 11919, [6413289, 7671784, 26549207, 13360181, 8930279, (-464263781 : Int), 143589227]), (5, 2, 49, 0, 7519, [16550073, 18545019, 56448995, 26814071, 12560180, (-729559782 : Int), 233999202]), (6, 2, 95, 0, 14119, [5226999, 5226999, 21162971, 9237552, 5226999, (-382548340 : Int), 179460301]), (7, 2, 62, 0, 9719, [(-32842886 : Int), (-3518881 : Int), 18088280, (-4830744 : Int), (-9692356 : Int), (-68340365 : Int), 192488939]), (8, 2, 87, 0, 9719, [9371334, 9371334, 37151970, 14989196, 4741228, (-553958227 : Int), 262483794]), (9, 2, 55, 0, 9719, [26496553, 28039921, 55820557, 29830229, 21866447, (-751361252 : Int), (-5914189 : Int)]), (11, 2, 45, 0, 5319, [63214890, 66034968, 105516074, 67571912, 66034968, (-1358104907 : Int), 3993231]), (16, 1, 3, 2, 6369, [(-631182290 : Int), (-315591145 : Int), (-1471973623 : Int), (-664154499 : Int), (-315591145 : Int), (-1471973623 : Int), 27256241168]), (17, 2, 57, 2, 5319, [0, 0, 50761421, 0, (-50761422 : Int), 0, 0]), (18, 2, 88, 0, 9719, [25150735, 25150735, 54474740, 30004630, 22063998, (-839135714 : Int), (-22693693 : Int)]), (19, 2, 51, 0, 5319, [88279751, 141861252, 144681331, 107611393, 93919909, (-1386621546 : Int), (-910028201 : Int)]), (20, 2, 77, 1, 5319, [56785109, 56785109, 101906373, 64385222, 59605188, (-1522459109 : Int), (-30637338 : Int)]), (21, 2, 63, 16, 7519, [45389014, 45389014, 113217183, 58834951, 41399122, (-744609656 : Int), (-744609656 : Int)]), (22, 1, 4, 32, 4169, [1036219716, 467738066, 3004317582, 1273686735, 525305828, (-49868073879 : Int), 1036219716]), (23, 2, 52, 19, 3119, [146354600, 146354600, 223302340, 174440525, 223302340, (-1758101956 : Int), (-1758101956 : Int)]), (24, 2, 96, 17, 9719, [18471036, 12297561, 41621566, 20840107, 13840930, (-551032000 : Int), (-29373393 : Int)]), (25, 2, 64, 2, 5319, [37721376, 26441060, 80022560, 41584884, 29261139, 221026508, (-1273615342 : Int)]), (26, 2, 89, 3, 5319, [39526226, 28245910, 81827411, 43178228, 31065989, (-1001082911 : Int), (-47896222 : Int)])] && chkRhoRep 11 [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)] [(0, 2, 90, 0, 7519, [(-12528262 : Int), (-870355101 : Int), (-12528262 : Int), (-8239128 : Int), (-6543424 : Int), (-4548478 : Int), 1242292858]), (1, 2, 56, 0, 5319, [(-99176537 : Int), (-347343486 : Int), (-48415116 : Int), (-51686408 : Int), (-48415116 : Int), (-34314721 : Int), 1623891708]), (2, 2, 90, 1, 7519, [(-12528262 : Int), (-870355101 : Int), (-6543424 : Int), (-8239128 : Int), (-12528262 : Int), (-4548478 : Int), 1242292858]), (3, 2, 50, 0, 5319, [(-19379583 : Int), (-1257394248 : Int), (-16559504 : Int), (-8141568 : Int), (-5279188 : Int), (-5279188 : Int), 1599345741]), (5, 2, 50, 1, 5319, [(-19379583 : Int), (-1257394248 : Int), (-5279188 : Int), (-8141568 : Int), (-16559504 : Int), (-5279188 : Int), 1599345741]), (6, 2, 78, 0, 7519, [(-1994947 : Int), (-1198962629 : Int), 0, 0, 0, 1994946, 1198962628]), (7, 2, 43, 0, 5319, [0, (-1567963903 : Int), 0, 0, 0, 0, 1567963902]), (8, 2, 78, 1, 7519, [(-1994947 : Int), (-1198962629 : Int), 0, 0, 0, 1994946, 1198962628]), (9, 2, 64, 0, 5319, [(-37721377 : Int), (-221026509 : Int), (-80022561 : Int), (-41584885 : Int), (-29261140 : Int), (-26441061 : Int), 1273615341]), (10, 1, 4, 0, 4169, [(-467738067 : Int), (-3004317583 : Int), (-1036219717 : Int), (-1273686736 : Int), (-1036219717 : Int), (-525305829 : Int), 49868073878]), (11, 2, 64, 1, 5319, [(-37721377 : Int), (-221026509 : Int), (-29261140 : Int), (-41584885 : Int), (-80022561 : Int), (-26441061 : Int), 1273615341]), (15, 2, 50, 14, 5319, [5279187, (-1599345742 : Int), 16559503, 8141567, 5279187, 19379582, 1257394247]), (17, 2, 50, 15, 5319, [5279187, (-1599345742 : Int), 5279187, 8141567, 16559503, 19379582, 1257394247]), (18, 2, 97, 0, 7519, [0, (-865806624 : Int), 0, 0, 0, 0, 865806623]), (20, 2, 97, 1, 7519, [0, (-865806624 : Int), 0, 0, 0, 0, 865806623]), (21, 2, 64, 14, 5319, [26441060, (-1273615342 : Int), 80022560, 41584884, 29261139, 37721376, 221026508]), (22, 1, 4, 14, 4169, [525305828, (-49868073879 : Int), 1036219716, 1273686735, 1036219716, 467738066, 3004317582]), (23, 2, 64, 15, 5319, [26441060, (-1273615342 : Int), 29261139, 41584884, 80022560, 37721376, 221026508]), (24, 2, 90, 14, 7519, [4548477, (-1242292859 : Int), 12528261, 8239127, 6543423, 12528261, 870355100]), (25, 2, 56, 14, 5319, [34314720, (-1623891709 : Int), 48415115, 51686407, 48415115, 99176536, 347343485]), (26, 2, 90, 15, 7519, [4548477, (-1242292859 : Int), 6543423, 8239127, 12528261, 12528261, 870355100])]
def checkRho_3 : Bool := chkRhoRep 12 [(84, 4), (59, 12), (59, 28), (7, 0), (50, 24), (50, 8), (80, 0)] [(1, 2, 70, 0, 14119, [389169204, (-30478080 : Int), (-10292514 : Int), (-13145053 : Int), (-13479709 : Int), (-8167718 : Int), (-38977265 : Int)]), (2, 2, 101, 0, 14119, [0, 0, 3187194, 0, (-3187195 : Int), 0, 0]), (3, 2, 70, 16, 14119, [389169204, (-10292514 : Int), (-30478080 : Int), (-13145053 : Int), (-8167718 : Int), (-13479709 : Int), (-38977265 : Int)]), (4, 1, 5, 0, 10769, [(-391401245 : Int), (-366329279 : Int), (-366329279 : Int), (-238183676 : Int), (-142074474 : Int), (-142074474 : Int), 14721422601]), (5, 2, 67, 1, 9719, [563181397, (-17125219 : Int), (-9408376 : Int), (-21014508 : Int), (-51079330 : Int), (-21755325 : Int), (-58796173 : Int)]), (6, 2, 101, 16, 14119, [0, 3187194, 0, 0, 0, (-3187195 : Int), 0]), (7, 2, 67, 17, 9719, [563181397, (-9408376 : Int), (-17125219 : Int), (-21014508 : Int), (-21755325 : Int), (-51079330 : Int), (-58796173 : Int)]), (8, 2, 99, 1, 9719, [0, 4630105, 4630105, 0, (-4630106 : Int), (-4630106 : Int), 0]), (9, 2, 71, 0, 14119, [(-12697784 : Int), 7487782, 7487782, 6170408, 4300587, 4300587, (-210303846 : Int)]), (11, 2, 69, 1, 9719, [(-17063484 : Int), 12260520, 12260520, 10184689, 7630414, 7630414, (-304130055 : Int)]), (15, 2, 69, 17, 9719, [(-17063484 : Int), 12260520, 12260520, 10184689, 7630414, 7630414, (-304130055 : Int)]), (17, 2, 66, 3, 5319, [(-27208122 : Int), 26373378, 26373378, 22115059, 17913141, 17913141, (-551742809 : Int)]), (18, 2, 102, 0, 14119, [(-223817551 : Int), 14159643, 14159643, 11620511, 7785253, 7785253, (-223817551 : Int)]), (19, 2, 68, 4, 9719, [(-265360634 : Int), 68006996, 38682992, 38767877, 34052886, 26336042, (-887338204 : Int)]), (20, 2, 100, 1, 9719, [(-323169051 : Int), 22545529, 17915423, 18625372, 17915423, 13285317, (-323169051 : Int)]), (21, 2, 68, 20, 9719, [(-265360634 : Int), 38682992, 68006996, 38767877, 26336042, 34052886, (-887338204 : Int)]), (22, 1, 6, 4, 6369, [(-27479981159 : Int), 690061234, 690061234, 438059349, 209609043, 209609043, 195478097]), (23, 2, 65, 4, 5319, [(-472239143 : Int), 83316412, 69216018, 81990975, 128437676, 74856175, (-1608730965 : Int)]), (24, 2, 100, 17, 9719, [(-323169051 : Int), 17915423, 22545529, 18625372, 13285317, 17915423, (-323169051 : Int)]), (25, 2, 65, 20, 5319, [(-472239143 : Int), 69216018, 83316412, 81990975, 74856175, 128437676, (-1608730965 : Int)]), (26, 2, 98, 3, 5319, [(-583282572 : Int), 39954878, 39954878, 40406091, 39954878, 39954878, (-583282572 : Int)])] && chkRhoRep 13 [(60, 4), (60, 12), (61, 28), (8, 0), (51, 24), (81, 8), (81, 0)] [(1, 2, 91, 0, 25119, [(-597158 : Int), 597157, 0, 0, 0, (-26872089 : Int), 26872088]), (2, 2, 109, 0, 25119, [0, 0, 0, 0, 0, 0, 0]), (3, 2, 92, 0, 22919, [4429512, 2466076, 4429512, 2407173, 1811597, (-100941577 : Int), 22754919]), (5, 2, 80, 1, 18519, [5689292, 3259355, 2449376, 3162157, 5689292, (-124717318 : Int), 28368702]), (6, 2, 110, 0, 20719, [4100584, 2652637, 4824557, 3235436, 2652637, (-118974854 : Int), (-15446692 : Int)]), (7, 2, 82, 0, 16319, [29759176, 10456523, 14133218, 15392487, 14133218, (-440857896 : Int), 21486610]), (8, 2, 105, 1, 16319, [5794472, 3956124, 3956124, 4627121, 6713646, (-150465103 : Int), (-19023225 : Int)]), (9, 2, 92, 8, 22919, [(-2466077 : Int), (-4429513 : Int), (-4429513 : Int), (-2407174 : Int), (-1811598 : Int), (-22754920 : Int), 100941576]), (11, 2, 80, 9, 18519, [(-3259356 : Int), (-5689293 : Int), (-2449377 : Int), (-3162158 : Int), (-5689293 : Int), (-28368703 : Int), 124717317]), (15, 2, 86, 0, 14119, [12060344, 9935547, 29058715, 14705715, 9935547, (-556322686 : Int), 157608895]), (16, 1, 5, 0, 10769, [391401244, 366329278, 366329278, 238183675, 142074473, 142074473, (-14721422602 : Int)]), (17, 2, 76, 1, 9719, [21273793, 18187056, 18187056, 24676921, 45967692, (-804428440 : Int), 232715299]), (18, 2, 110, 8, 20719, [(-2652638 : Int), (-4100585 : Int), (-4824558 : Int), (-3235437 : Int), (-2652638 : Int), 15446691, 118974853]), (19, 2, 82, 8, 16319, [(-10456524 : Int), (-29759177 : Int), (-14133219 : Int), (-15392488 : Int), (-14133219 : Int), (-21486611 : Int), 440857895]), (20, 2, 105, 9, 16319, [(-3956125 : Int), (-5794473 : Int), (-3956125 : Int), (-4627122 : Int), (-6713647 : Int), 19023224, 150465102]), (21, 2, 86, 8, 14119, [(-9935548 : Int), (-12060345 : Int), (-29058716 : Int), (-14705716 : Int), (-9935548 : Int), (-157608896 : Int), 556322685]), (22, 1, 5, 8, 10769, [(-366329279 : Int), (-391401245 : Int), (-366329279 : Int), (-238183676 : Int), (-142074474 : Int), 14721422601, (-142074474 : Int)]), (23, 2, 76, 9, 9719, [(-18187057 : Int), (-21273794 : Int), (-18187057 : Int), (-24676922 : Int), (-45967693 : Int), (-232715300 : Int), 804428439]), (24, 2, 106, 17, 11919, [(-1258495 : Int), 1258494, 0, 0, 0, (-210168639 : Int), 210168638]), (25, 2, 78, 2, 7519, [(-1994947 : Int), 1994946, 0, 0, 0, (-1198962629 : Int), 1198962628]), (26, 2, 103, 19, 7519, [(-1994947 : Int), 1994946, 0, 0, 0, (-333156005 : Int), 333156004])] && chkRhoRep 14 [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)] [(0, 2, 110, 0, 20719, [4100584, 2652637, 4824557, 3235436, 2652637, (-118974854 : Int), (-15446692 : Int)]), (1, 2, 79, 0, 16319, [7066609, 3389913, 7066609, 4938721, 4309087, (-108749311 : Int), (-60033091 : Int)]), (2, 2, 105, 0, 16319, [5794472, 3956124, 6713646, 4627121, 3956124, (-150465103 : Int), (-19023225 : Int)]), (3, 2, 93, 0, 18519, [(-583185 : Int), 226794, 226794, 915276, 1036773, (-7872996 : Int), (-45132027 : Int)]), (5, 2, 81, 0, 14119, [(-84992 : Int), 977406, 5226999, 1800764, (-2209789 : Int), (-9646576 : Int), (-58516893 : Int)]), (7, 2, 94, 0, 16319, [(-23611741 : Int), (-6147436 : Int), (-7066610 : Int), (-10453766 : Int), (-9824132 : Int), 290745756, (-40156873 : Int)]), (8, 2, 111, 0, 16319, [0, 0, 2757521, 0, (-2757522 : Int), 0, 0]), (9, 2, 83, 0, 14119, [11380409, 12442807, 15630002, 9855867, 8193214, (-136292939 : Int), (-185163256 : Int)]), (11, 2, 73, 1, 9719, [19693384, 21236752, 19693384, 17108241, 21236752, (-194834860 : Int), (-265829818 : Int)]), (15, 2, 95, 0, 14119, [(-5227000 : Int), (-5227000 : Int), (-21162972 : Int), (-9237553 : Int), (-5227000 : Int), 382548339, (-179460302 : Int)]), (16, 1, 5, 2, 10769, [(-391401245 : Int), (-142074474 : Int), (-366329279 : Int), (-238183676 : Int), (-142074474 : Int), (-366329279 : Int), 14721422601]), (17, 2, 87, 1, 9719, [(-9371335 : Int), (-9371335 : Int), (-4741229 : Int), (-14989197 : Int), (-37151971 : Int), 553958226, (-262483795 : Int)]), (18, 2, 107, 0, 11919, [13350113, 13350113, 18384092, 12670526, 10833123, (-232056381 : Int), (-232056381 : Int)]), (19, 2, 75, 8, 7519, [44974065, 82878042, 54948796, 52016225, 48963957, (-270227424 : Int), (-988408033 : Int)]), (20, 2, 104, 1, 7519, [26269450, 26269450, 28264396, 24593695, 28264396, (-362745046 : Int), (-362745046 : Int)]), (21, 2, 88, 8, 9719, [25150735, 25150735, 54474740, 30004630, 22063998, (-22693693 : Int), (-839135714 : Int)]), (22, 1, 6, 8, 6369, [690061234, 195478097, 690061234, 438059349, 209609043, (-27479981159 : Int), 209609043]), (23, 2, 77, 8, 5319, [56785109, 56785109, 59605188, 64385222, 101906373, (-30637338 : Int), (-1522459109 : Int)]), (24, 2, 112, 17, 11919, [8386609, 3352630, 8386609, 5624213, 4611125, 3352630, (-237019885 : Int)]), (25, 2, 90, 2, 7519, [12528261, 4548477, 12528261, 8239127, 6543423, 870355100, (-1242292859 : Int)]), (26, 2, 108, 19, 7519, [14571086, 6591302, 14571086, 10042558, 8586248, 6591302, (-374443411 : Int)])] && chkRhoRep 15 [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)] [(0, 2, 112, 0, 11919, [8386609, 8386609, 3352630, 5624213, 3352630, 4611125, (-237019885 : Int)]), (1, 2, 84, 0, 9719, [11988887, 10445519, 19705731, 5676509, 4272044, 4272044, (-204082725 : Int)]), (2, 2, 106, 0, 11919, [1258494, 0, 210168638, 0, (-1258495 : Int), 0, (-210168639 : Int)]), (3, 2, 85, 0, 7519, [69392206, 33483175, (-620859157 : Int), 35887086, 23508445, 33483175, (-283713260 : Int)]), (5, 2, 72, 0, 7519, [0, 0, 243383428, 0, 0, 0, (-243383429 : Int)]), (6, 2, 108, 0, 7519, [14571086, 8586248, 6591302, 10042558, 6591302, 14571086, (-374443411 : Int)]), (7, 2, 74, 0, 5319, [23711223, 9610829, 37811618, 11965595, 9610829, 20891144, (-371099831 : Int)]), (8, 2, 103, 0, 7519, [1994946, 0, 333156004, 0, (-1994947 : Int), 0, (-333156005 : Int)]), (9, 2, 96, 0, 9719, [18471036, 41621566, (-551032000 : Int), 20840107, 12297561, 13840930, (-29373393 : Int)]), (11, 2, 84, 45, 9719, [(-4272045 : Int), (-10445520 : Int), 204082724, (-5676510 : Int), (-11988888 : Int), (-4272045 : Int), (-19705732 : Int)]), (12, 1, 6, 0, 6369, [195478097, 690061234, 690061234, 438059349, 209609043, 209609043, (-27479981159 : Int)]), (15, 2, 89, 16, 5319, [39526226, 31065989, (-1001082911 : Int), 43178228, 28245910, 81827411, (-47896222 : Int)]), (17, 2, 74, 45, 5319, [(-9610830 : Int), (-9610830 : Int), 371099830, (-11965596 : Int), (-23711224 : Int), (-20891145 : Int), (-37811619 : Int)]), (19, 2, 96, 45, 9719, [(-12297562 : Int), (-41621567 : Int), 29373392, (-20840108 : Int), (-18471037 : Int), (-13840931 : Int), 551031999]), (20, 2, 112, 45, 11919, [(-3352631 : Int), (-8386610 : Int), 237019884, (-5624214 : Int), (-8386610 : Int), (-4611126 : Int), (-3352631 : Int)]), (21, 2, 97, 16, 7519, [0, 0, (-865806624 : Int), 0, 0, 0, 865806623]), (22, 1, 6, 30, 6369, [(-209609044 : Int), (-690061235 : Int), 27479981158, (-438059350 : Int), (-195478098 : Int), (-209609044 : Int), (-690061235 : Int)]), (23, 2, 85, 45, 7519, [(-23508446 : Int), (-33483176 : Int), 283713259, (-35887087 : Int), (-69392207 : Int), (-33483176 : Int), 620859156]), (24, 2, 113, 16, 7519, [0, 0, 0, 0, 0, 0, 0]), (25, 2, 89, 30, 5319, [(-28245911 : Int), (-31065990 : Int), 47896221, (-43178229 : Int), (-39526227 : Int), (-81827412 : Int), 1001082910]), (26, 2, 108, 45, 7519, [(-6591303 : Int), (-8586249 : Int), 374443410, (-10042559 : Int), (-14571087 : Int), (-14571087 : Int), (-6591303 : Int)])]
def checkBucketsS1 : Bool := checkBucketS1 2 (3007584, (-103421808 : Int), 4632022296, (-76653408 : Int), (-999002592 : Int)) && checkBucketS1 4 (1670788080, (-403162560 : Int), 6519072528, (-178907880 : Int), (-1181119608 : Int)) && checkBucketS1 6 (982146272, (-157018776 : Int), 2833674168, (-311989152 : Int), (-541336464 : Int)) && checkBucketS1 8 (701784, (-39226032 : Int), 2686604832, (-139979376 : Int), (-354096720 : Int))
def checkBucketsS2 : Bool := checkBucketS2 2 (61482264624, (-996882423936 : Int), 13308684393984, 5781516393984, (-2920942424064 : Int)) && checkBucketS2 4 (664238466360, (-6006443663040 : Int), 157132669109760, 20659237109760, (-69329659560960 : Int)) && checkBucketS2 6 (2463220647792, (-6820398242688 : Int), 129314368284672, 1323448284672, (-65891022861312 : Int)) && checkBucketS2 8 (1194828448512, (-4740638832768 : Int), 128162698248192, 11008522248192, (-46774567007232 : Int)) && checkBucketS2 10 (2311831187760, (-4533303296640 : Int), 33236923484160, (-1315252515840 : Int), (-9924546063360 : Int)) && checkBucketS2 12 (1025764489200, (-1872856252800 : Int), 44404618099200, (-1403221900800 : Int), (-18997447603200 : Int)) && checkBucketS2 14 (602623813752, (-852922360128 : Int), 19777054828032, (-812569171968 : Int), (-5517844687872 : Int)) && checkBucketS2 16 (321511544064, (-467431716096 : Int), 2545934529024, (-81369470976 : Int), (-792373883904 : Int)) && checkBucketS2 18 (579374545776, (-354585809664 : Int), 1424519356416, (-43368643584 : Int), 117693425664) && checkBucketS2 20 (649328832, (-17547061248 : Int), 1205270157312, (-31401842688 : Int), (-699687370752 : Int)) && checkBucketS2 22 (0, 0, 97248000000, (-4320000000 : Int), (-92928000000 : Int))
def checkBucketPAll : Bool := checkBucketP [[(36, 4), (37, 12), (27, 28), (11, 0), (27, 24), (16, 8), (65, 0)], [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)], [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)], [(56, 4), (57, 12), (57, 28), (14, 0), (47, 24), (47, 8), (79, 0)], [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)], [(75, 4), (40, 12), (30, 28), (0, 0), (30, 24), (20, 8), (66, 0)], [(71, 4), (41, 36), (41, 44), (1, 0), (21, 24), (21, 8), (71, 0)], [(42, 4), (42, 12), (31, 28), (2, 0), (31, 24), (67, 8), (67, 0)], [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)], [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)], [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)], [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)], [(84, 4), (59, 12), (59, 28), (7, 0), (50, 24), (50, 8), (80, 0)], [(60, 4), (60, 12), (61, 28), (8, 0), (51, 24), (81, 8), (81, 0)], [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)], [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)]] (7955760, (-9515592 : Int), 85001376, (-6602304 : Int), (-47338560 : Int))
def checkBucketUAll : Bool := checkBucketU (17390152176, 118191476736, 133880610816, 133880610816, 535522443264)
def checkBucketRhoAll : Bool := checkBucketRho (22646421436620165528, (-19868167779162637248 : Int), 678797705093620412376, 32013771681829490760, (-692832076528425190992 : Int))

end FastM

theorem t_checkOhGroup : FastM.checkOhGroup = true := by rfl
theorem t_checkOhNatVsParam : FastM.checkOhNatVsParam = true := by rfl
theorem t_checkFiveInvAvg : FastM.checkFiveInvAvg = true := by rfl
theorem t_checkKineticS1S2 : FastM.checkKineticS1S2 = true := by rfl
theorem t_checkR0Orbs : FastM.checkR0Orbs = true := by rfl
theorem t_checkS1Orbs : FastM.checkS1Orbs = true := by rfl
theorem t_checkR1Orbs : FastM.checkR1Orbs = true := by rfl
theorem t_checkT2Orbs : FastM.checkT2Orbs = true := by rfl
theorem t_checkS2Orbs : FastM.checkS2Orbs = true := by rfl
theorem t_checkPOrbs : FastM.checkPOrbs = true := by rfl
theorem t_checkStabV2S1 : FastM.checkStabV2S1 = true := by rfl
theorem t_checkStabV2S2 : FastM.checkStabV2S2 = true := by rfl
theorem t_checkStabU0T2 : FastM.checkStabU0T2 = true := by rfl
theorem t_checkStabP : FastM.checkStabP = true := by rfl
theorem t_checkStabRho : FastM.checkStabRho = true := by rfl
theorem t_checkR0V2 : FastM.checkR0V2 = true := by rfl
theorem t_checkR1V2 : FastM.checkR1V2 = true := by rfl
theorem t_checkT2V2 : FastM.checkT2V2 = true := by rfl
theorem t_checkV2Sums : FastM.checkV2Sums = true := by rfl
theorem t_checkS1N1 : FastM.checkS1N1 = true := by rfl
theorem t_checkS2N2_a : FastM.checkS2N2_a = true := by rfl
theorem t_checkS2N2_b : FastM.checkS2N2_b = true := by rfl
theorem t_checkS2N2_c : FastM.checkS2N2_c = true := by rfl
theorem t_checkR1W : FastM.checkR1W = true := by rfl
theorem t_checkRho_0 : FastM.checkRho_0 = true := by rfl
theorem t_checkRho_1 : FastM.checkRho_1 = true := by rfl
theorem t_checkRho_2 : FastM.checkRho_2 = true := by rfl
theorem t_checkRho_3 : FastM.checkRho_3 = true := by rfl
theorem t_checkBucketsS1 : FastM.checkBucketsS1 = true := by rfl
theorem t_checkBucketsS2 : FastM.checkBucketsS2 = true := by rfl
theorem t_checkBucketPAll : FastM.checkBucketPAll = true := by rfl
theorem t_checkBucketUAll : FastM.checkBucketUAll = true := by rfl
theorem t_checkBucketRhoAll : FastM.checkBucketRhoAll = true := by rfl

/-! ### Section 4B: `O_h` group bridge, orbit compression, `fiveInv` averaging, and equivariant evaluators -/

section OhBridge

-- 1. Pure Bool/Nat/Int/List destructors for `FastM`
lemma intBle_eq_true {a b : ℤ} (h : FastM.intBle a b = true) : a ≤ b := by
  unfold FastM.intBle at h
  cases hd : b - a with
  | ofNat n => rw [Int.ofNat_eq_natCast] at hd; omega
  | negSucc n => simp [hd] at h

lemma intBeq_eq_true {a b : ℤ} (h : FastM.intBeq a b = true) : a = b := by
  unfold FastM.intBeq at h
  cases hd : b - a with
  | ofNat n =>
    cases n with
    | zero => rw [Int.ofNat_eq_natCast] at hd; omega
    | succ m => rw [hd] at h; cases h
  | negSucc n => rw [hd] at h; cases h

lemma listBeq_eq_true : ∀ {a b : List ℕ}, FastM.listBeq a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [FastM.listBeq, Bool.and_eq_true, Nat.beq_eq] at h
    exact congrArg₂ List.cons h.1 (listBeq_eq_true h.2)
  | [], _ :: _, h => by simp [FastM.listBeq] at h
  | _ :: _, [], h => by simp [FastM.listBeq] at h

lemma listMem_iff : ∀ {x : ℕ} {xs : List ℕ}, FastM.listMem x xs = true ↔ x ∈ xs
  | _, [] => by simp [FastM.listMem]
  | x, y :: ys => by
    simp only [FastM.listMem, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, listMem_iff]

lemma mem_rangeM_go : ∀ (k : ℕ) (acc : List ℕ) (x : ℕ),
    x ∈ FastM.rangeM.go k acc ↔ x < k ∨ x ∈ acc
  | 0, acc, x => by simp [FastM.rangeM.go]
  | k + 1, acc, x => by
    rw [FastM.rangeM.go, mem_rangeM_go]; simp only [List.mem_cons]
    constructor
    · rintro (h1 | rfl | h2) <;> [exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inr h2]
    · rintro (h1 | h2)
      · by_cases hxk : x = k <;> [exact Or.inr (Or.inl hxk); exact Or.inl (by omega)]
      · exact Or.inr (Or.inr h2)

lemma mem_rangeM {x n : ℕ} : x ∈ FastM.rangeM n ↔ x < n := by
  unfold FastM.rangeM; rw [mem_rangeM_go]; simp

lemma rangeM_go_nodup : ∀ (k : ℕ) (acc : List ℕ),
    acc.Nodup → (∀ y ∈ acc, k ≤ y) → (FastM.rangeM.go k acc).Nodup
  | 0, acc, hnd, _ => hnd
  | k + 1, acc, hnd, hge => by
    rw [FastM.rangeM.go]
    refine rangeM_go_nodup k (k :: acc) (List.nodup_cons.mpr ⟨fun hm => by have := hge k hm; omega, hnd⟩) ?_
    intro y hy; rcases List.mem_cons.mp hy with rfl | hm <;> [omega; exact le_trans (Nat.le_succ _) (hge y hm)]

lemma rangeM_nodup (n : ℕ) : (FastM.rangeM n).Nodup :=
  rangeM_go_nodup n [] List.nodup_nil (fun _ h => nomatch h)

lemma all_rangeM {n : ℕ} {f : ℕ → Bool} (h : (FastM.rangeM n).all f = true) {k : ℕ} (hk : k < n) :
    f k = true :=
  List.all_eq_true.mp h k (mem_rangeM.mpr hk)

lemma any_rangeM {n : ℕ} {f : ℕ → Bool} (h : (FastM.rangeM n).any f = true) :
    ∃ k < n, f k = true := by
  obtain ⟨k, hkm, hfk⟩ := List.any_eq_true.mp h
  exact ⟨k, mem_rangeM.mp hkm, hfk⟩

lemma list_nodup_of_lt : ∀ {xs : List ℕ}, xs.Pairwise (· < ·) → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => lt_irrefl x (h.1 x hm), list_nodup_of_lt h.2⟩

lemma checkKeysStrict_imp_pairwise : ∀ {ks : List ℕ},
    FastM.checkKeysStrict ks = true → ks.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [FastM.checkKeysStrict, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := checkKeysStrict_imp_pairwise h.2
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hcr
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hcr)

lemma checkKeysStrict_nodup {ks : List ℕ} (h : FastM.checkKeysStrict ks = true) : ks.Nodup :=
  list_nodup_of_lt (checkKeysStrict_imp_pairwise h)

lemma eraseNat_eq_erase : ∀ (x : ℕ) (xs : List ℕ), FastM.eraseNat x xs = xs.erase x
  | _, [] => rfl
  | x, y :: ys => by
    unfold FastM.eraseNat List.erase
    by_cases hxy : x = y
    · subst hxy; simp [FastM.eraseNat, List.erase]
    · have hne : (y == x) = false := by simp [Ne.symm hxy]
      have hne2 : Nat.beq x y = false := by
        cases h : Nat.beq x y
        · rfl
        · exact absurd (Nat.beq_eq.mp h) hxy
      change (match Nat.beq x y with | true => ys | false => y :: FastM.eraseNat x ys) =
        (match y == x with | true => ys | false => y :: ys.erase x)
      rw [hne, hne2]; exact congrArg (y :: ·) (eraseNat_eq_erase x ys)

lemma insertNat_perm : ∀ (x : ℕ) (xs : List ℕ), (FastM.insertNat x xs).Perm (x :: xs)
  | x, [] => List.Perm.refl _
  | x, y :: ys => by
    unfold FastM.insertNat
    cases hb : Nat.ble x y
    · dsimp only
      exact (List.Perm.cons y (insertNat_perm x ys)).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

lemma insertNat_sorted : ∀ (x : ℕ) {xs : List ℕ},
    xs.Pairwise (· ≤ ·) → (FastM.insertNat x xs).Pairwise (· ≤ ·)
  | x, [], _ => List.pairwise_singleton _ _
  | x, y :: ys, h => by
    rw [List.pairwise_cons] at h
    unfold FastM.insertNat
    cases hb : Nat.ble x y
    · dsimp only; rw [List.pairwise_cons]
      have hyx : y ≤ x := by
        have hnot : ¬ (x ≤ y) := by rw [← Nat.ble_eq]; simp [hb]
        omega
      refine ⟨fun z hz => ?_, insertNat_sorted x h.2⟩
      have hzm := (insertNat_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hzm with rfl | hzy <;> [exact hyx; exact h.1 z hzy]
    · dsimp only; rw [List.pairwise_cons]
      have hxy : x ≤ y := Nat.ble_eq.mp hb
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hz with rfl | hzy <;> [exact hxy; exact le_trans hxy (h.1 z hzy)]

lemma insertSort_perm : ∀ xs : List ℕ, (FastM.insertSort xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (insertNat_perm x _).trans (List.Perm.cons x (insertSort_perm xs))

lemma insertSort_sorted : ∀ xs : List ℕ, (FastM.insertSort xs).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => insertNat_sorted x (insertSort_sorted xs)

lemma insertSort_eq_of_perm {xs ys : List ℕ} (h : xs.Perm ys) :
    FastM.insertSort xs = FastM.insertSort ys :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (insertSort_sorted xs) (insertSort_sorted ys)
    ((insertSort_perm xs).trans (h.trans (insertSort_perm ys).symm))

lemma insertSort_eq_self {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·)) :
    FastM.insertSort xs = xs :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (insertSort_sorted xs) hs (insertSort_perm xs)

lemma insertNat_eq_insert_of_sorted {x : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·)) :
    FastM.insertNat x xs = FastM.insertSort (x :: xs) :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (insertNat_sorted x hs) (insertSort_sorted (x :: xs))
    ((insertNat_perm x xs).trans (insertSort_perm (x :: xs)).symm)

lemma insertNat_mem {x y : ℕ} {xs : List ℕ} : y ∈ FastM.insertNat x xs ↔ y = x ∨ y ∈ xs := by
  rw [(insertNat_perm x xs).mem_iff, List.mem_cons]

lemma insertNat_nodup {x : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hx : x ∉ xs) :
    (FastM.insertNat x xs).Nodup :=
  (insertNat_perm x xs).nodup_iff.mpr (List.nodup_cons.mpr ⟨hx, hnd⟩)

lemma insertNat_lt {x : ℕ} {xs : List ℕ} (hx : x < 27) (hxs : ∀ y ∈ xs, y < 27) :
    ∀ y ∈ FastM.insertNat x xs, y < 27 := fun y hy => by
  rcases insertNat_mem.mp hy with rfl | hm <;> [exact hx; exact hxs y hm]

lemma modeOfList_insertNat (x : ℕ) (xs : List ℕ) :
    modeOfList (FastM.insertNat x xs) = insert (modeOfNat x) (modeOfList xs) := by
  ext m; simp only [modeOfList, List.mem_toFinset, List.mem_map, Finset.mem_insert, insertNat_mem]
  constructor
  · rintro ⟨y, rfl | hy, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, rfl⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨y, Or.inr hy, rfl⟩

lemma modeOfList_eraseNat_mem {x : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hx : x ∈ xs)
    (hlt : ∀ y ∈ xs, y < 27) :
    modeOfList (FastM.eraseNat x xs) = (modeOfList xs).erase (modeOfNat x) := by
  rw [eraseNat_eq_erase]
  ext m; simp only [modeOfList, List.mem_toFinset, List.mem_map, Finset.mem_erase]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hym : y ∈ xs := List.mem_of_mem_erase hy
    have hne : y ≠ x := fun h => by
      subst h
      have hnot : ∀ {l : List ℕ}, l.Nodup → y ∉ l.erase y := by
        intro l hl; induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.nodup_cons] at hl
          by_cases ha : a = y
          · subst ha; simp [List.erase, hl.1]
          · rw [List.erase_cons_tail (fun hb => ha (beq_iff_eq.mp hb))]; exact fun hm => by
              rcases List.mem_cons.mp hm with he | hm'
              · exact ha he.symm
              · exact ih hl.2 hm'
      exact hnot hnd hy
    exact ⟨fun he => hne (modeOfNat_injOn (hlt y hym) (hlt x hx) he), ⟨y, hym, rfl⟩⟩
  · rintro ⟨hne, ⟨y, hy, rfl⟩⟩
    have hyx : y ≠ x := fun h => hne (congrArg modeOfNat h)
    exact ⟨y, (List.mem_erase_of_ne hyx).mpr hy, rfl⟩

lemma countLt_eq_filter_length : ∀ (p : ℕ) (xs : List ℕ),
    FastM.countLt p xs = (xs.filter (fun y => decide (y < p))).length
  | _, [] => rfl
  | p, y :: ys => by
    rw [FastM.countLt, List.filter_cons, countLt_eq_filter_length p ys]
    by_cases hlt : y < p
    · have hblt : Nat.blt y p = true := by rw [Nat.blt_eq]; exact hlt
      rw [hblt]; simp only [decide_eq_true hlt, List.length_cons]
      change 1 + (ys.filter (fun y => decide (y < p))).length = (ys.filter (fun y => decide (y < p))).length + 1
      omega
    · have hblt : Nat.blt y p = false := by cases h : Nat.blt y p <;> [rfl; exact absurd (Nat.blt_eq.mp h) hlt]
      rw [hblt]; simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, zero_add]

lemma removeSign_modeOfList {xs : List ℕ} {p : ℕ} (hnd : xs.Nodup)
    (hlt : ∀ x ∈ xs, x < 27) (hp : p < 27) :
    removeSign (modeOfList xs) (modeOfNat p) = (FastM.removeSignM xs p : ℝ) := by
  unfold removeSign FastM.removeSignM
  rw [modeIndex_modeOfNat hp]
  have hcard : ((modeOfList xs).filter fun j => modeIndex j < p).card = FastM.countLt p xs := by
    rw [countLt_eq_filter_length]
    have hnd2 : ((xs.filter (fun y => decide (y < p))).map modeOfNat).Nodup :=
      (hnd.filter _).map_on (fun a ha b hb he =>
        modeOfNat_injOn (hlt a (List.mem_of_mem_filter ha)) (hlt b (List.mem_of_mem_filter hb)) he)
    have hset : ((modeOfList xs).filter fun j => modeIndex j < p) =
        ((xs.filter (fun y => decide (y < p))).map modeOfNat).toFinset := by
      ext m; simp only [Finset.mem_filter, modeOfList, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hm⟩; exact ⟨y, ⟨hy, by rwa [modeIndex_modeOfNat (hlt y hy)] at hm⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hm⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by rwa [modeIndex_modeOfNat (hlt y hy)]⟩
    rw [hset, List.toFinset_card_of_nodup hnd2, List.length_map]
  rw [hcard]
  cases hm : FastM.countLt p xs % 2 with
  | zero =>
    change (-1 : ℝ) ^ FastM.countLt p xs = ((1 : ℤ) : ℝ)
    rw [Int.cast_one, ← Nat.div_add_mod (FastM.countLt p xs) 2, hm, add_zero, pow_mul]; norm_num
  | succ m =>
    have hm1 : FastM.countLt p xs % 2 = 1 := by omega
    change (-1 : ℝ) ^ FastM.countLt p xs = ((-1 : ℤ) : ℝ)
    rw [Int.cast_neg, Int.cast_one, ← Nat.div_add_mod (FastM.countLt p xs) 2, hm1, pow_add, pow_mul]; norm_num

-- 2. Group action `ohAct : Fin 48 → Mode → Mode` and its algebraic laws
lemma ohNatM_lt (g : Fin 48) {k : ℕ} (hk : k < 27) : FastM.ohNatM g.val k < 27 := by
  have hg := all_rangeM t_checkOhGroup g.isLt
  simp only [Bool.and_eq_true, Nat.blt_eq] at hg
  have hk' := all_rangeM hg.1.1.2 hk
  simp only [Bool.and_eq_true, Nat.blt_eq] at hk'
  exact hk'.1.1

def ohAct (g : Fin 48) (p : Mode) : Mode :=
  modeOfNat (FastM.ohNatM g.val (modeIndex p))

def ohInv (g : Fin 48) : Fin 48 :=
  ⟨FastM.ohInvM g.val, by
    have hg := all_rangeM t_checkOhGroup g.isLt
    simp only [Bool.and_eq_true, Nat.blt_eq] at hg
    exact hg.1.1.1⟩

lemma ohAct_modeOfNat (g : Fin 48) {k : ℕ} (hk : k < 27) :
    ohAct g (modeOfNat k) = modeOfNat (FastM.ohNatM g.val k) := by
  unfold ohAct; rw [modeIndex_modeOfNat hk]

lemma modeIndex_ohAct (g : Fin 48) (p : Mode) :
    modeIndex (ohAct g p) = FastM.ohNatM g.val (modeIndex p) :=
  modeIndex_modeOfNat (ohNatM_lt g (modeIndex_lt p))

lemma ohAct_inv_left (g : Fin 48) (p : Mode) : ohAct (ohInv g) (ohAct g p) = p := by
  have hg := all_rangeM t_checkOhGroup g.isLt
  simp only [Bool.and_eq_true] at hg
  have hk := all_rangeM hg.1.1.2 (modeIndex_lt p)
  simp only [Bool.and_eq_true, Nat.beq_eq] at hk
  apply modeIndex_injective
  rw [modeIndex_ohAct, modeIndex_ohAct]; exact hk.2

lemma ohAct_inv_right (g : Fin 48) (p : Mode) : ohAct g (ohAct (ohInv g) p) = p := by
  have hg := all_rangeM t_checkOhGroup g.isLt
  simp only [Bool.and_eq_true] at hg
  have hk := all_rangeM hg.1.1.2 (modeIndex_lt p)
  simp only [Bool.and_eq_true, Nat.beq_eq] at hk
  apply modeIndex_injective
  rw [modeIndex_ohAct, modeIndex_ohAct]; exact hk.1.2

lemma ohAct_injective (g : Fin 48) : Function.Injective (ohAct g) :=
  Function.LeftInverse.injective (ohAct_inv_left g)

def ohEquiv (g : Fin 48) : Mode ≃ Mode :=
  ⟨ohAct g, ohAct (ohInv g), ohAct_inv_left g, ohAct_inv_right g⟩

def actS (g : Fin 48) (S : Finset Mode) : Finset Mode := S.image (ohAct g)

lemma actS_card (g : Fin 48) (S : Finset Mode) : (actS g S).card = S.card :=
  Finset.card_image_of_injective S (ohAct_injective g)

lemma actS_erase (g : Fin 48) (S : Finset Mode) (p : Mode) :
    actS g (S.erase p) = (actS g S).erase (ohAct g p) :=
  Finset.image_erase (ohAct_injective g) S p

lemma actS_insert (g : Fin 48) (S : Finset Mode) (p : Mode) :
    actS g (insert p S) = insert (ohAct g p) (actS g S) :=
  Finset.image_insert (ohAct g) p S

lemma actS_sdiff (g : Fin 48) (A B : Finset Mode) :
    actS g (A \ B) = actS g A \ actS g B := by
  ext p; simp only [actS, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨q, ⟨hA, hB⟩, rfl⟩; exact ⟨⟨q, hA, rfl⟩, fun ⟨r, hr, he⟩ => hB (ohAct_injective g he ▸ hr)⟩
  · rintro ⟨⟨q, hA, rfl⟩, hn⟩; exact ⟨q, ⟨hA, fun hB => hn ⟨q, hB, rfl⟩⟩, rfl⟩

lemma actS_inv_left (g : Fin 48) (S : Finset Mode) : actS (ohInv g) (actS g S) = S := by
  ext p; simp only [actS, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩; rwa [ohAct_inv_left]
  · intro hp; exact ⟨ohAct g p, ⟨p, hp, rfl⟩, ohAct_inv_left g p⟩

lemma actS_inv_right (g : Fin 48) (S : Finset Mode) : actS g (actS (ohInv g) S) = S := by
  ext p; simp only [actS, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩; rwa [ohAct_inv_right]
  · intro hp; exact ⟨ohAct (ohInv g) p, ⟨p, hp, rfl⟩, ohAct_inv_right g p⟩

lemma actS_injective (g : Fin 48) : Function.Injective (actS g) :=
  Function.LeftInverse.injective (actS_inv_left g)

lemma ohParam_valid (g : Fin 48) :
    let ((p0, p1, p2), sid) := FastM.ohParam g.val
    p0 < 3 ∧ p1 < 3 ∧ p2 < 3 ∧ p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ sid < 8 := by
  fin_cases g <;> norm_num [FastM.ohParam]

lemma mom_modeOfNat (k : ℕ) :
    FastM.momX k = momentum (modeOfNat k) 0 ∧
    FastM.momY k = momentum (modeOfNat k) 1 ∧
    FastM.momZ k = momentum (modeOfNat k) 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [FastM.momX, FastM.momY, FastM.momZ, momentum, modeOfNat]

def permOfId (pid : ℕ) : ℕ × ℕ × ℕ :=
  match pid with
  | 0 => (0, 1, 2) | 1 => (0, 2, 1) | 2 => (1, 0, 2)
  | 3 => (1, 2, 0) | 4 => (2, 0, 1) | _ => (2, 1, 0)

theorem ohParam_eq_div (g : Fin 48) :
    FastM.ohParam g.val = (permOfId (g.val / 8), g.val % 8) := by
  fin_cases g <;> rfl

lemma base3_digits (q0 q1 q2 : ℕ) (h0 : q0 < 3) (h1 : q1 < 3) (h2 : q2 < 3) :
    (q0 + 3 * q1 + 9 * q2) % 3 = q0 ∧
    ((q0 + 3 * q1 + 9 * q2) / 3) % 3 = q1 ∧
    ((q0 + 3 * q1 + 9 * q2) / 9) % 3 = q2 := by omega

lemma ohAct_momentum_of (g : Fin 48) (p : Mode) {p0 p1 p2 sid : ℕ}
    (hpar : FastM.ohParam g.val = ((p0, p1, p2), sid))
    (h0 : p0 < 3) (h1 : p1 < 3) (h2 : p2 < 3) :
    let fl (ax : ℕ) (v : ℤ) : ℤ := if (sid / 2 ^ ax) % 2 = 0 then v else -v
    momentum (ohAct g p) 0 = fl 0 (momentum p ⟨p0, h0⟩) ∧
    momentum (ohAct g p) 1 = fl 1 (momentum p ⟨p1, h1⟩) ∧
    momentum (ohAct g p) 2 = fl 2 (momentum p ⟨p2, h2⟩) := by
  have hvp := all_rangeM (all_rangeM t_checkOhNatVsParam g.isLt) (modeIndex_lt p)
  have hpar' := hpar
  unfold FastM.ohParam at hpar'
  rw [hpar'] at hvp
  dsimp only at hvp
  have hvp_eq := Nat.beq_eq.mp hvp
  have hm := mom_modeOfNat (modeIndex p)
  rw [modeOfNat_modeIndex] at hm
  have hbnd : ∀ ax : Fin 3, -1 ≤ momentum p ax ∧ momentum p ax ≤ 1 := fun ax => by
    unfold momentum; have := (p ax).isLt; omega
  have hfl_b : ∀ (a : ℕ) (v : ℤ), -1 ≤ v → v ≤ 1 →
      let q := ((if (sid / 2 ^ a) % 2 = 0 then v else -v) + 1).toNat
      q < 3 ∧ (q : ℤ) - 1 = if (sid / 2 ^ a) % 2 = 0 then v else -v := fun a v h1 h2 => by
    split_ifs <;> omega
  have hq0 := hfl_b 0 (momentum p ⟨p0, h0⟩) (hbnd _).1 (hbnd _).2
  have hq1 := hfl_b 1 (momentum p ⟨p1, h1⟩) (hbnd _).1 (hbnd _).2
  have hq2 := hfl_b 2 (momentum p ⟨p2, h2⟩) (hbnd _).1 (hbnd _).2
  have hget : ∀ (x : ℕ),
      (match x with | 0 => FastM.momX (modeIndex p) | 1 => FastM.momY (modeIndex p) | _ => FastM.momZ (modeIndex p)) =
      (if hx : x < 3 then momentum p ⟨x, hx⟩ else FastM.momZ (modeIndex p)) := by
    intro x; rcases x with _ | _ | _ | n <;> simp [hm.1, hm.2.1, hm.2.2]
  have hfl_eq : ∀ (a : ℕ) (v : ℤ),
      (match (sid / 2 ^ a) % 2 with | 0 => v | _ => -v) =
      (if (sid / 2 ^ a) % 2 = 0 then v else -v) := fun a v => by
    cases (sid / 2 ^ a) % 2 <;> simp
  have hvp' : FastM.ohNatM g.val (modeIndex p) =
      ((if (sid / 2 ^ 0) % 2 = 0 then momentum p ⟨p0, h0⟩ else -momentum p ⟨p0, h0⟩) + 1).toNat +
      3 * ((if (sid / 2 ^ 1) % 2 = 0 then momentum p ⟨p1, h1⟩ else -momentum p ⟨p1, h1⟩) + 1).toNat +
      9 * ((if (sid / 2 ^ 2) % 2 = 0 then momentum p ⟨p2, h2⟩ else -momentum p ⟨p2, h2⟩) + 1).toNat := by
    rw [hvp_eq]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · apply congrArg (fun z : ℤ => (z + 1).toNat)
      cases (sid / 2 ^ 0) % 2
      · simp only [↓reduceIte]; rcases p0 with _ | _ | _ | n <;> first | exact hm.1 | exact hm.2.1 | exact hm.2.2 | omega
      · simp only [Nat.succ_ne_zero, ↓reduceIte]; apply congrArg Neg.neg; rcases p0 with _ | _ | _ | n <;> first | exact hm.1 | exact hm.2.1 | exact hm.2.2 | omega
    · apply congrArg (fun z : ℤ => 3 * (z + 1).toNat)
      cases (sid / 2 ^ 1) % 2
      · simp only [↓reduceIte]; rcases p1 with _ | _ | _ | n <;> first | exact hm.1 | exact hm.2.1 | exact hm.2.2 | omega
      · simp only [Nat.succ_ne_zero, ↓reduceIte]; apply congrArg Neg.neg; rcases p1 with _ | _ | _ | n <;> first | exact hm.1 | exact hm.2.1 | exact hm.2.2 | omega
    · apply congrArg (fun z : ℤ => 9 * (z + 1).toNat)
      cases (sid / 2 ^ 2) % 2
      · simp only [↓reduceIte]; rcases p2 with _ | _ | _ | n <;> first | exact hm.1 | exact hm.2.1 | exact hm.2.2 | omega
      · simp only [Nat.succ_ne_zero, ↓reduceIte]; apply congrArg Neg.neg; rcases p2 with _ | _ | _ | n <;> first | exact hm.1 | exact hm.2.1 | exact hm.2.2 | omega
  have hidx : modeIndex (ohAct g p) =
      ((if (sid / 2 ^ 0) % 2 = 0 then momentum p ⟨p0, h0⟩ else -momentum p ⟨p0, h0⟩) + 1).toNat +
      3 * ((if (sid / 2 ^ 1) % 2 = 0 then momentum p ⟨p1, h1⟩ else -momentum p ⟨p1, h1⟩) + 1).toNat +
      9 * ((if (sid / 2 ^ 2) % 2 = 0 then momentum p ⟨p2, h2⟩ else -momentum p ⟨p2, h2⟩) + 1).toNat := by
    rw [modeIndex_ohAct]; exact hvp'
  unfold ohAct momentum modeOfNat
  rw [show FastM.ohNatM g.val (modeIndex p) = modeIndex (ohAct g p) from (modeIndex_ohAct g p).symm, hidx]
  set q0 := ((if (sid / 2 ^ 0) % 2 = 0 then momentum p ⟨p0, h0⟩ else -momentum p ⟨p0, h0⟩) + 1).toNat
  set q1 := ((if (sid / 2 ^ 1) % 2 = 0 then momentum p ⟨p1, h1⟩ else -momentum p ⟨p1, h1⟩) + 1).toNat
  set q2 := ((if (sid / 2 ^ 2) % 2 = 0 then momentum p ⟨p2, h2⟩ else -momentum p ⟨p2, h2⟩) + 1).toNat
  have hd := base3_digits q0 q1 q2 hq0.1 hq1.1 hq2.1
  refine ⟨?_, ?_, ?_⟩
  · change (((q0 + 3 * q1 + 9 * q2) % 3 : ℕ) : ℤ) - 1 = _; rw [hd.1]; exact hq0.2
  · change ((((q0 + 3 * q1 + 9 * q2) / 3) % 3 : ℕ) : ℤ) - 1 = _; rw [hd.2.1]; exact hq1.2
  · change ((((q0 + 3 * q1 + 9 * q2) / 9) % 3 : ℕ) : ℤ) - 1 = _; rw [hd.2.2]; exact hq2.2

lemma permOfId_cases (pid : ℕ) :
    permOfId pid = (0, 1, 2) ∨ permOfId pid = (0, 2, 1) ∨ permOfId pid = (1, 0, 2) ∨
    permOfId pid = (1, 2, 0) ∨ permOfId pid = (2, 0, 1) ∨ permOfId pid = (2, 1, 0) := by
  unfold permOfId
  rcases pid with _ | _ | _ | _ | _ | n <;> simp

lemma permOfId_lt {pid : ℕ} :
    (permOfId pid).1 < 3 ∧ (permOfId pid).2.1 < 3 ∧ (permOfId pid).2.2 < 3 := by
  rcases permOfId_cases pid with h | h | h | h | h | h <;> rw [h] <;> decide

lemma permOfId_ne {pid : ℕ} :
    (permOfId pid).1 ≠ (permOfId pid).2.1 ∧ (permOfId pid).1 ≠ (permOfId pid).2.2 ∧
    (permOfId pid).2.1 ≠ (permOfId pid).2.2 := by
  rcases permOfId_cases pid with h | h | h | h | h | h <;> rw [h] <;> decide

lemma ohAct_momentum (g : Fin 48) (p : Mode) :
    let pp := permOfId (g.val / 8)
    let sid := g.val % 8
    let fl (ax : ℕ) (v : ℤ) : ℤ := if (sid / 2 ^ ax) % 2 = 0 then v else -v
    momentum (ohAct g p) 0 = fl 0 (momentum p ⟨pp.1, permOfId_lt.1⟩) ∧
    momentum (ohAct g p) 1 = fl 1 (momentum p ⟨pp.2.1, permOfId_lt.2.1⟩) ∧
    momentum (ohAct g p) 2 = fl 2 (momentum p ⟨pp.2.2, permOfId_lt.2.2⟩) :=
  ohAct_momentum_of g p (ohParam_eq_div g) permOfId_lt.1 permOfId_lt.2.1 permOfId_lt.2.2

lemma permOfId_fin_cases (pid : ℕ) :
    let p := permOfId pid
    ((⟨p.1, permOfId_lt.1⟩ : Fin 3), (⟨p.2.1, permOfId_lt.2.1⟩ : Fin 3), (⟨p.2.2, permOfId_lt.2.2⟩ : Fin 3)) = (0, 1, 2) ∨
    ((⟨p.1, permOfId_lt.1⟩ : Fin 3), (⟨p.2.1, permOfId_lt.2.1⟩ : Fin 3), (⟨p.2.2, permOfId_lt.2.2⟩ : Fin 3)) = (0, 2, 1) ∨
    ((⟨p.1, permOfId_lt.1⟩ : Fin 3), (⟨p.2.1, permOfId_lt.2.1⟩ : Fin 3), (⟨p.2.2, permOfId_lt.2.2⟩ : Fin 3)) = (1, 0, 2) ∨
    ((⟨p.1, permOfId_lt.1⟩ : Fin 3), (⟨p.2.1, permOfId_lt.2.1⟩ : Fin 3), (⟨p.2.2, permOfId_lt.2.2⟩ : Fin 3)) = (1, 2, 0) ∨
    ((⟨p.1, permOfId_lt.1⟩ : Fin 3), (⟨p.2.1, permOfId_lt.2.1⟩ : Fin 3), (⟨p.2.2, permOfId_lt.2.2⟩ : Fin 3)) = (2, 0, 1) ∨
    ((⟨p.1, permOfId_lt.1⟩ : Fin 3), (⟨p.2.1, permOfId_lt.2.1⟩ : Fin 3), (⟨p.2.2, permOfId_lt.2.2⟩ : Fin 3)) = (2, 1, 0) := by
  rcases permOfId_cases pid with h | h | h | h | h | h <;> simp [h]

def dotMode (a b : Mode) : ℤ :=
  momentum a 0 * momentum b 0 + momentum a 1 * momentum b 1 + momentum a 2 * momentum b 2

lemma ohAct_dot (g : Fin 48) (a b : Mode) : dotMode (ohAct g a) (ohAct g b) = dotMode a b := by
  have hfl2 : ∀ (ax : ℕ) (x y : ℤ),
      (if ((g.val % 8) / 2 ^ ax) % 2 = 0 then x else -x) * (if ((g.val % 8) / 2 ^ ax) % 2 = 0 then y else -y) = x * y := by
    intro ax x y; split_ifs <;> ring
  have ha := ohAct_momentum g a
  have hb := ohAct_momentum g b
  unfold dotMode
  rw [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, hfl2, hfl2, hfl2]
  rcases permOfId_fin_cases (g.val / 8) with hp | hp | hp | hp | hp | hp <;>
    (rcases Prod.mk.inj hp with ⟨e0, e12⟩; rcases Prod.mk.inj e12 with ⟨e1, e2⟩
     rw [e0, e1, e2]; try ring)

lemma ohAct_normSq (g : Fin 48) (p : Mode) : normSq (ohAct g p) = normSq p := by
  have := ohAct_dot g p p
  unfold dotMode at this; rw [normSq_expand, normSq_expand]; linarith [sq (momentum (ohAct g p) 0), sq (momentum (ohAct g p) 1), sq (momentum (ohAct g p) 2), sq (momentum p 0), sq (momentum p 1), sq (momentum p 2)]

lemma ohAct_mem_fermiSea (g : Fin 48) (p : Mode) : ohAct g p ∈ fermiSea ↔ p ∈ fermiSea := by
  simp only [fermiSea, Finset.mem_filter, Finset.mem_univ, true_and, ohAct_normSq]

lemma actS_fermiSea (g : Fin 48) : actS g fermiSea = fermiSea := by
  ext p; simp only [actS, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact (ohAct_mem_fermiSea g q).mpr hq
  · intro hp; exact ⟨ohAct (ohInv g) p, (ohAct_mem_fermiSea (ohInv g) p).mpr hp, ohAct_inv_right g p⟩

lemma ohAct_kinetic (g : Fin 48) (S : Finset Mode) : kineticEnergy (actS g S) = kineticEnergy S := by
  unfold kineticEnergy actS
  have h1 : ∑ p ∈ S.image (ohAct g), normSq p = ∑ p ∈ S, normSq p := by
    rw [Finset.sum_image (fun a _ b _ h => ohAct_injective g h)]
    simp_rw [ohAct_normSq]
  have h2 : ∑ ax : Fin 3, (∑ p ∈ S.image (ohAct g), momentum p ax) ^ 2 =
      ∑ ax : Fin 3, (∑ p ∈ S, momentum p ax) ^ 2 := by
    simp_rw [Finset.sum_image (fun a _ b _ h => ohAct_injective g h)]
    have hsum_fl : ∀ (k : ℕ) (f : Mode → ℤ),
        (∑ p ∈ S, if ((g.val % 8) / 2 ^ k) % 2 = 0 then f p else -f p) ^ 2 = (∑ p ∈ S, f p) ^ 2 := by
      intro k f; split_ifs
      · rfl
      · simp [Finset.sum_neg_distrib]
    have ha := fun p => ohAct_momentum g p
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp_rw [(ha _).1, (ha _).2.1, (ha _).2.2]
    rw [hsum_fl, hsum_fl, hsum_fl]
    rcases permOfId_fin_cases (g.val / 8) with hp | hp | hp | hp | hp | hp <;>
      (rcases Prod.mk.inj hp with ⟨e0, e12⟩; rcases Prod.mk.inj e12 with ⟨e1, e2⟩
       rw [e0, e1, e2]; try ring)
  rw [h1, h2]

-- Faithful group multiplication `ohMul` on `Fin 48`
def idOfPerm (a b c : ℕ) : ℕ :=
  match a, b, c with
  | 0, 1, 2 => 0 | 0, 2, 1 => 1 | 1, 0, 2 => 2
  | 1, 2, 0 => 3 | 2, 0, 1 => 4 | _, _, _ => 5

lemma idOfPerm_lt (a b c : ℕ) : idOfPerm a b c < 6 := by
  unfold idOfPerm
  rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> rcases c with _ | _ | _ | _ <;> simp

def pickAxis (q0 q1 q2 a : ℕ) : ℕ := match a with | 0 => q0 | 1 => q1 | _ => q2

lemma pickAxis_permOfId_lt (pid a : ℕ) (ha : a < 3) :
    pickAxis (permOfId pid).1 (permOfId pid).2.1 (permOfId pid).2.2 a < 3 := by
  rcases permOfId_cases pid with h | h | h | h | h | h <;> rw [h] <;> interval_cases a <;> decide

lemma permOfId_idOfPerm_pick (pg ph : ℕ) (hpg : pg < 6) (hph : ph < 6) :
    permOfId (idOfPerm
      (pickAxis (permOfId ph).1 (permOfId ph).2.1 (permOfId ph).2.2 (permOfId pg).1)
      (pickAxis (permOfId ph).1 (permOfId ph).2.1 (permOfId ph).2.2 (permOfId pg).2.1)
      (pickAxis (permOfId ph).1 (permOfId ph).2.1 (permOfId ph).2.2 (permOfId pg).2.2)) =
    (pickAxis (permOfId ph).1 (permOfId ph).2.1 (permOfId ph).2.2 (permOfId pg).1,
     pickAxis (permOfId ph).1 (permOfId ph).2.1 (permOfId ph).2.2 (permOfId pg).2.1,
     pickAxis (permOfId ph).1 (permOfId ph).2.1 (permOfId ph).2.2 (permOfId pg).2.2) := by
  interval_cases pg <;> interval_cases ph <;> rfl

lemma add3_lt_8 (a b c : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) : a + 2 * b + 4 * c < 8 := by omega

def ohMul (g h : Fin 48) : Fin 48 :=
  let (p0, p1, p2) := permOfId (g.val / 8)
  let (q0, q1, q2) := permOfId (h.val / 8)
  let r0 := pickAxis q0 q1 q2 p0
  let r1 := pickAxis q0 q1 q2 p1
  let r2 := pickAxis q0 q1 q2 p2
  let pid := idOfPerm r0 r1 r2
  let bit (s ax : ℕ) : ℕ := (s / 2 ^ ax) % 2
  let b0 := (bit (g.val % 8) 0 + bit (h.val % 8) p0) % 2
  let b1 := (bit (g.val % 8) 1 + bit (h.val % 8) p1) % 2
  let b2 := (bit (g.val % 8) 2 + bit (h.val % 8) p2) % 2
  let sid := b0 + 2 * b1 + 4 * b2
  ⟨8 * pid + sid, by
    have hpid : pid < 6 := idOfPerm_lt r0 r1 r2
    have hsid : sid < 8 := add3_lt_8 b0 b1 b2 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    omega⟩

lemma ohMul_div (g h : Fin 48) :
    (ohMul g h).val / 8 =
    idOfPerm (pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).1)
             (pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).2.1)
             (pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).2.2) := by
  unfold ohMul; dsimp only
  rw [Nat.mul_add_div (by omega : 0 < 8)]
  have hs := add3_lt_8
    ((((g.val % 8) / 2 ^ 0) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).1) % 2) % 2)
    ((((g.val % 8) / 2 ^ 1) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).2.1) % 2) % 2)
    ((((g.val % 8) / 2 ^ 2) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).2.2) % 2) % 2)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [Nat.div_eq_of_lt hs, Nat.add_zero]

lemma ohMul_mod (g h : Fin 48) :
    (ohMul g h).val % 8 =
    (((g.val % 8) / 2 ^ 0) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).1) % 2) % 2 +
    2 * ((((g.val % 8) / 2 ^ 1) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).2.1) % 2) % 2) +
    4 * ((((g.val % 8) / 2 ^ 2) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).2.2) % 2) % 2) := by
  unfold ohMul; dsimp only
  have hs := add3_lt_8
    ((((g.val % 8) / 2 ^ 0) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).1) % 2) % 2)
    ((((g.val % 8) / 2 ^ 1) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).2.1) % 2) % 2)
    ((((g.val % 8) / 2 ^ 2) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).2.2) % 2) % 2)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

lemma ohAct_one (p : Mode) : ohAct 0 p = p := by
  have hm := ohAct_momentum 0 p
  simp only [Fin.val_zero, Nat.zero_div, Nat.zero_mod, permOfId, ite_true] at hm
  apply funext; intro ax; fin_cases ax
  · have h : momentum (ohAct 0 p) 0 = momentum p 0 := hm.1
    change ((ohAct 0 p 0).val : ℤ) - 1 = ((p 0).val : ℤ) - 1 at h
    change ohAct 0 p 0 = p 0; exact Fin.ext (by omega)
  · have h : momentum (ohAct 0 p) 1 = momentum p 1 := hm.2.1
    change ((ohAct 0 p 1).val : ℤ) - 1 = ((p 1).val : ℤ) - 1 at h
    change ohAct 0 p 1 = p 1; exact Fin.ext (by omega)
  · have h : momentum (ohAct 0 p) 2 = momentum p 2 := hm.2.2
    change ((ohAct 0 p 2).val : ℤ) - 1 = ((p 2).val : ℤ) - 1 at h
    change ohAct 0 p 2 = p 2; exact Fin.ext (by omega)

lemma actS_one (S : Finset Mode) : actS 0 S = S := by
  ext p; simp [actS, ohAct_one]

lemma pack3_bits (a b c : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (a + 2 * b + 4 * c) / 2 ^ 0 % 2 = a ∧
    (a + 2 * b + 4 * c) / 2 ^ 1 % 2 = b ∧
    (a + 2 * b + 4 * c) / 2 ^ 2 % 2 = c := by
  change (a + 2 * b + 4 * c) / 1 % 2 = a ∧ (a + 2 * b + 4 * c) / 2 % 2 = b ∧ (a + 2 * b + 4 * c) / 4 % 2 = c
  omega

lemma flip_flip (b1 b2 : ℕ) (h1 : b1 < 2) (h2 : b2 < 2) (v : ℤ) :
    (if b1 = 0 then (if b2 = 0 then v else -v) else -(if b2 = 0 then v else -v)) =
    (if (b1 + b2) % 2 = 0 then v else -v) := by
  interval_cases b1 <;> interval_cases b2 <;> simp

lemma mom_ohAct_pick (h : Fin 48) (p : Mode) (ax : Fin 3) :
    momentum (ohAct h p) ax =
    let q := permOfId (h.val / 8)
    let v := momentum p ⟨pickAxis q.1 q.2.1 q.2.2 ax.val, pickAxis_permOfId_lt _ _ ax.isLt⟩
    if ((h.val % 8) / 2 ^ ax.val) % 2 = 0 then v else -v := by
  have h3 := ohAct_momentum h p
  fin_cases ax
  · exact h3.1
  · exact h3.2.1
  · exact h3.2.2

lemma mul_p1 (g h m : Fin 48)
    (hpm : permOfId (m.val / 8) =
      (pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).1,
       pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).2.1,
       pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).2.2))
    (ax : Fin 3) :
    pickAxis (permOfId (m.val / 8)).1 (permOfId (m.val / 8)).2.1 (permOfId (m.val / 8)).2.2 ax.val =
    pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2
      (pickAxis (permOfId (g.val / 8)).1 (permOfId (g.val / 8)).2.1 (permOfId (g.val / 8)).2.2 ax.val) := by
  rw [hpm]; fin_cases ax <;> rfl

lemma mul_p2 (g h m : Fin 48) (p : Mode) (ax : Fin 3)
    (hpm : permOfId (m.val / 8) =
      (pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).1,
       pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).2.1,
       pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).2.2))
    (hb : m.val % 8 / 2 ^ ax.val % 2 =
      ((g.val % 8) / 2 ^ ax.val % 2 +
       (h.val % 8) / 2 ^ (pickAxis (permOfId (g.val / 8)).1 (permOfId (g.val / 8)).2.1 (permOfId (g.val / 8)).2.2 ax.val) % 2) % 2) :
    momentum (ohAct m p) ax = momentum (ohAct g (ohAct h p)) ax := by
  have h2pos : 0 < 2 := by omega
  rw [mom_ohAct_pick m p ax, mom_ohAct_pick g (ohAct h p) ax]
  dsimp only
  rw [mom_ohAct_pick h p ⟨pickAxis (permOfId (g.val / 8)).1 (permOfId (g.val / 8)).2.1 (permOfId (g.val / 8)).2.2 ax.val, pickAxis_permOfId_lt _ _ ax.isLt⟩]
  dsimp only
  rw [flip_flip _ _ (Nat.mod_lt _ h2pos) (Nat.mod_lt _ h2pos), ← hb]
  have hidx : (⟨pickAxis (permOfId (m.val / 8)).1 (permOfId (m.val / 8)).2.1 (permOfId (m.val / 8)).2.2 ax.val, pickAxis_permOfId_lt _ _ ax.isLt⟩ : Fin 3) =
      ⟨pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2
        (pickAxis (permOfId (g.val / 8)).1 (permOfId (g.val / 8)).2.1 (permOfId (g.val / 8)).2.2 ax.val), pickAxis_permOfId_lt _ _ (pickAxis_permOfId_lt _ _ ax.isLt)⟩ :=
    Fin.ext (mul_p1 g h m hpm ax)
  rw [hidx]

lemma mul_p3 (a b : Mode) (ax : Fin 3) (h : momentum a ax = momentum b ax) : a ax = b ax := by
  unfold momentum at h
  exact Fin.ext (by omega)

lemma ohAct_mul_aux (g h m : Fin 48) (p : Mode)
    (hpm : permOfId (m.val / 8) =
      (pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).1,
       pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).2.1,
       pickAxis (permOfId (h.val / 8)).1 (permOfId (h.val / 8)).2.1 (permOfId (h.val / 8)).2.2 (permOfId (g.val / 8)).2.2))
    (hb0 : m.val % 8 / 2 ^ 0 % 2 = ((g.val % 8) / 2 ^ 0 % 2 + (h.val % 8) / 2 ^ (permOfId (g.val / 8)).1 % 2) % 2)
    (hb1 : m.val % 8 / 2 ^ 1 % 2 = ((g.val % 8) / 2 ^ 1 % 2 + (h.val % 8) / 2 ^ (permOfId (g.val / 8)).2.1 % 2) % 2)
    (hb2 : m.val % 8 / 2 ^ 2 % 2 = ((g.val % 8) / 2 ^ 2 % 2 + (h.val % 8) / 2 ^ (permOfId (g.val / 8)).2.2 % 2) % 2) :
    ohAct m p = ohAct g (ohAct h p) := by
  funext ax
  apply mul_p3
  fin_cases ax
  · exact mul_p2 g h m p 0 hpm hb0
  · exact mul_p2 g h m p 1 hpm hb1
  · exact mul_p2 g h m p 2 hpm hb2

lemma ohAct_mul (g h : Fin 48) (p : Mode) : ohAct (ohMul g h) p = ohAct g (ohAct h p) := by
  have hpg : g.val / 8 < 6 := by have := g.isLt; omega
  have hph : h.val / 8 < 6 := by have := h.isLt; omega
  have hpm := permOfId_idOfPerm_pick (g.val / 8) (h.val / 8) hpg hph
  rw [← ohMul_div g h] at hpm
  have hb := pack3_bits
    ((((g.val % 8) / 2 ^ 0) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).1) % 2) % 2)
    ((((g.val % 8) / 2 ^ 1) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).2.1) % 2) % 2)
    ((((g.val % 8) / 2 ^ 2) % 2 + ((h.val % 8) / 2 ^ (permOfId (g.val / 8)).2.2) % 2) % 2)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  rw [← ohMul_mod g h] at hb
  exact ohAct_mul_aux g h (ohMul g h) p hpm hb.1 hb.2.1 hb.2.2

lemma actS_mul (g h : Fin 48) (S : Finset Mode) : actS (ohMul g h) S = actS g (actS h S) := by
  ext p; simp only [actS, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨ohAct h q, ⟨q, hq, rfl⟩, (ohAct_mul g h q).symm⟩
  · rintro ⟨r, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, ohAct_mul g h q⟩

lemma permOfId_inj {p1 p2 : ℕ} (h1 : p1 < 6) (h2 : p2 < 6) (he : permOfId p1 = permOfId p2) : p1 = p2 := by
  interval_cases p1 <;> interval_cases p2 <;> first | rfl | cases he

lemma ohAct_eq_imp_eq {g1 g2 : Fin 48} (h : ∀ p : Mode, ohAct g1 p = ohAct g2 p) : g1 = g2 := by
  have heq : ∀ p ax, momentum (ohAct g1 p) ax = momentum (ohAct g2 p) ax :=
    fun p ax => congrArg (fun m => momentum m ax) (h p)
  have h1 : g1.val / 8 < 6 := by have := g1.isLt; omega
  have h2 : g2.val / 8 < 6 := by have := g2.isLt; omega
  have hfl_ne : ∀ (b : ℕ) (v : ℤ), (if b = 0 then v else -v) ≠ 0 ↔ v ≠ 0 := by
    intro b v; split_ifs <;> simp
  have hp_eq : g1.val / 8 = g2.val / 8 := by
    have hpos : ∀ (g : Fin 48) (a ax : Fin 3),
        (let ea : Mode := fun i => if i = a then ⟨2, by omega⟩ else ⟨1, by omega⟩;
         momentum (ohAct g ea) ax ≠ 0) ↔
        pickAxis (permOfId (g.val / 8)).1 (permOfId (g.val / 8)).2.1 (permOfId (g.val / 8)).2.2 ax.val = a.val := by
      intro g a ax
      have hm := ohAct_momentum g (fun i => if i = a then ⟨2, by omega⟩ else ⟨1, by omega⟩)
      have hchk : ∀ (x : ℕ) (hx : x < 3),
          (momentum (fun i => if i = a then (⟨2, by omega⟩ : Fin 3) else ⟨1, by omega⟩) ⟨x, hx⟩ ≠ 0) ↔ x = a.val := by
        intro x hx; unfold momentum; by_cases hx' : x = a.val
        · have : (⟨x, hx⟩ : Fin 3) = a := Fin.ext hx'; simp [this, hx']
        · have : (⟨x, hx⟩ : Fin 3) ≠ a := fun hc => hx' (congrArg Fin.val hc); simp [this, hx']
      fin_cases ax
      · dsimp only [pickAxis]; change momentum (ohAct g _) 0 ≠ 0 ↔ _; rw [hm.1, hfl_ne]; exact hchk _ permOfId_lt.1
      · dsimp only [pickAxis]; change momentum (ohAct g _) 1 ≠ 0 ↔ _; rw [hm.2.1, hfl_ne]; exact hchk _ permOfId_lt.2.1
      · dsimp only [pickAxis]; change momentum (ohAct g _) 2 ≠ 0 ↔ _; rw [hm.2.2, hfl_ne]; exact hchk _ permOfId_lt.2.2
    have hmatch : ∀ a ax : Fin 3,
        pickAxis (permOfId (g1.val / 8)).1 (permOfId (g1.val / 8)).2.1 (permOfId (g1.val / 8)).2.2 ax.val = a.val ↔
        pickAxis (permOfId (g2.val / 8)).1 (permOfId (g2.val / 8)).2.1 (permOfId (g2.val / 8)).2.2 ax.val = a.val :=
      fun a ax => (hpos g1 a ax).symm.trans ((by dsimp only; rw [heq] : _ ↔ _).trans (hpos g2 a ax))
    have hp0 := (hmatch ⟨(permOfId (g1.val / 8)).1, permOfId_lt.1⟩ 0).mp rfl
    have hp1 := (hmatch ⟨(permOfId (g1.val / 8)).2.1, permOfId_lt.2.1⟩ 1).mp rfl
    have hp2 := (hmatch ⟨(permOfId (g1.val / 8)).2.2, permOfId_lt.2.2⟩ 2).mp rfl
    exact permOfId_inj h1 h2 (Prod.ext hp0.symm (Prod.ext hp1.symm hp2.symm))
  have hsid_eq : g1.val % 8 = g2.val % 8 := by
    let eall : Mode := fun _ => ⟨2, by omega⟩
    have h1m := ohAct_momentum g1 eall
    have h2m := ohAct_momentum g2 eall
    have he0 := heq eall 0; have he1 := heq eall 1; have he2 := heq eall 2
    have hone : ∀ ax : Fin 3, momentum eall ax = 1 := fun _ => rfl
    rw [h1m.1, h2m.1, hone, hone] at he0
    rw [h1m.2.1, h2m.2.1, hone, hone] at he1
    rw [h1m.2.2, h2m.2.2, hone, hone] at he2
    have hbe : ∀ a b : ℕ, (if a % 2 = 0 then (1 : ℤ) else -1) = (if b % 2 = 0 then 1 else -1) → a % 2 = b % 2 := by
      intro a b hab; by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> simp [ha, hb] at hab ⊢ <;> omega
    dsimp only at he0 he1 he2
    have b0 : (g1.val % 8) % 2 = (g2.val % 8) % 2 := hbe (g1.val % 8) (g2.val % 8) (by simpa using he0)
    have b1 : ((g1.val % 8) / 2) % 2 = ((g2.val % 8) / 2) % 2 := hbe (g1.val % 8 / 2) (g2.val % 8 / 2) (by simpa using he1)
    have b2 : ((g1.val % 8) / 4) % 2 = ((g2.val % 8) / 4) % 2 := hbe (g1.val % 8 / 4) (g2.val % 8 / 4) (by simpa using he2)
    omega
  exact Fin.ext (by omega)

lemma ohMul_inv_left (g : Fin 48) : ohMul (ohInv g) g = 0 :=
  ohAct_eq_imp_eq fun p => by rw [ohAct_mul, ohAct_inv_left, ohAct_one]

lemma ohMul_inv_right (g : Fin 48) : ohMul g (ohInv g) = 0 :=
  ohAct_eq_imp_eq fun p => by rw [ohAct_mul, ohAct_inv_right, ohAct_one]

lemma ohMul_assoc (a b c : Fin 48) : ohMul (ohMul a b) c = ohMul a (ohMul b c) :=
  ohAct_eq_imp_eq fun p => by simp only [ohAct_mul]

lemma ohMul_one (g : Fin 48) : ohMul g 0 = g :=
  ohAct_eq_imp_eq fun p => by rw [ohAct_mul, ohAct_one]

lemma ohOne_mul (g : Fin 48) : ohMul 0 g = g :=
  ohAct_eq_imp_eq fun p => by rw [ohAct_mul, ohAct_one]

def ohMulRightEquiv (h : Fin 48) : Fin 48 ≃ Fin 48 :=
  ⟨fun g => ohMul g h, fun g => ohMul g (ohInv h),
   fun g => by dsimp only; rw [ohMul_assoc, ohMul_inv_right, ohMul_one],
   fun g => by dsimp only; rw [ohMul_assoc, ohMul_inv_left, ohMul_one]⟩

def ohMulLeftEquiv (h : Fin 48) : Fin 48 ≃ Fin 48 :=
  ⟨fun g => ohMul h g, fun g => ohMul (ohInv h) g,
   fun g => by dsimp only; rw [← ohMul_assoc, ohMul_inv_left, ohOne_mul],
   fun g => by dsimp only; rw [← ohMul_assoc, ohMul_inv_right, ohOne_mul]⟩

def ohInvEquiv : Fin 48 ≃ Fin 48 :=
  ⟨ohInv, ohInv,
   fun g => ohAct_eq_imp_eq fun p =>
     (congrArg (ohAct (ohInv (ohInv g))) (ohAct_inv_left g p).symm).trans (ohAct_inv_left (ohInv g) (ohAct g p)),
   fun g => ohAct_eq_imp_eq fun p =>
     (congrArg (ohAct (ohInv (ohInv g))) (ohAct_inv_left g p).symm).trans (ohAct_inv_left (ohInv g) (ohAct g p))⟩

-- 3. `permSign`: clean unordered-pair definition & exact group/cocycle laws
def permSign (g : Fin 48) (S : Finset Mode) : ℝ :=
  (-1 : ℝ) ^ ((S ×ˢ S).filter fun ab =>
    modeIndex ab.1 < modeIndex ab.2 ∧ modeIndex (ohAct g ab.2) < modeIndex (ohAct g ab.1)).card

lemma permSign_sq (g : Fin 48) (S : Finset Mode) : permSign g S ^ 2 = 1 := by
  unfold permSign; rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma permSign_one (S : Finset Mode) : permSign 0 S = 1 := by
  unfold permSign
  have : ((S ×ˢ S).filter fun ab =>
      modeIndex ab.1 < modeIndex ab.2 ∧ modeIndex (ohAct 0 ab.2) < modeIndex (ohAct 0 ab.1)) = ∅ := by
    ext ab; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, ohAct_one]
    intro _ h1 h2; omega
  simp [this]

lemma neg_one_pow_card_xor {α : Type*} [DecidableEq α] (U : Finset α)
    (P Q R : α → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hxor : ∀ x ∈ U, R x ↔ (P x ∧ ¬Q x) ∨ (¬P x ∧ Q x)) :
    (-1 : ℝ) ^ (U.filter R).card = (-1 : ℝ) ^ (U.filter P).card * (-1 : ℝ) ^ (U.filter Q).card := by
  rw [← pow_add]
  apply neg_one_pow_eq_of_mod_two
  have h1 := Finset.card_sdiff_add_card_inter (U.filter P) (U.filter Q)
  have h2 := Finset.card_sdiff_add_card_inter (U.filter Q) (U.filter P)
  rw [Finset.inter_comm] at h2
  have hdisj : Disjoint (U.filter P \ U.filter Q) (U.filter Q \ U.filter P) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have heq : U.filter R = (U.filter P \ U.filter Q) ∪ (U.filter Q \ U.filter P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hx, hr⟩
      rcases (hxor x hx).mp hr with ⟨hp, hnq⟩ | ⟨hnp, hq⟩
      · left; exact ⟨⟨hx, hp⟩, fun h => hnq h.2⟩
      · right; exact ⟨⟨hx, hq⟩, fun h => hnp h.2⟩
    · rintro (⟨⟨hx, hp⟩, hnq⟩ | ⟨⟨hx, hq⟩, hnp⟩)
      · exact ⟨hx, (hxor x hx).mpr (Or.inl ⟨hp, fun h => hnq ⟨hx, h⟩⟩)⟩
      · exact ⟨hx, (hxor x hx).mpr (Or.inr ⟨fun h => hnp ⟨hx, h⟩, hq⟩)⟩
  rw [heq, Finset.card_union_of_disjoint hdisj]; omega

lemma permSign_mul (g h : Fin 48) (S : Finset Mode) :
    permSign (ohMul g h) S = permSign g (actS h S) * permSign h S := by
  unfold permSign
  have hcard_g2 : ((actS h S ×ˢ actS h S).filter fun ab =>
      modeIndex ab.1 < modeIndex ab.2 ∧ modeIndex (ohAct g ab.2) < modeIndex (ohAct g ab.1)).card =
      ((S ×ˢ S).filter fun ab =>
        modeIndex ab.1 < modeIndex ab.2 ∧
        ((modeIndex (ohAct h ab.1) < modeIndex (ohAct h ab.2) ∧
          modeIndex (ohAct g (ohAct h ab.2)) < modeIndex (ohAct g (ohAct h ab.1))) ∨
         (modeIndex (ohAct h ab.2) < modeIndex (ohAct h ab.1) ∧
          modeIndex (ohAct g (ohAct h ab.1)) < modeIndex (ohAct g (ohAct h ab.2))))).card := by
    symm
    apply Finset.card_bij (fun ab _ =>
      if modeIndex (ohAct h ab.1) < modeIndex (ohAct h ab.2)
      then (ohAct h ab.1, ohAct h ab.2) else (ohAct h ab.2, ohAct h ab.1))
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_product, actS, Finset.mem_image] at hab ⊢
      split_ifs with hlt
      · refine ⟨⟨⟨ab.1, hab.1.1, rfl⟩, ⟨ab.2, hab.1.2, rfl⟩⟩, hlt, ?_⟩
        rcases hab.2.2 with ⟨_, hg⟩ | ⟨hgt, _⟩ <;> [exact hg; omega]
      · rcases hab.2.2 with ⟨h1, _⟩ | ⟨hgt, hg⟩
        · exact absurd h1 hlt
        · exact ⟨⟨⟨ab.2, hab.1.2, rfl⟩, ⟨ab.1, hab.1.1, rfl⟩⟩, hgt, hg⟩
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_product] at ha hb
      by_cases ha1 : modeIndex (ohAct h a.1) < modeIndex (ohAct h a.2) <;>
        by_cases hb1 : modeIndex (ohAct h b.1) < modeIndex (ohAct h b.2) <;>
        simp only [ha1, hb1, ite_true, ite_false, Prod.mk.injEq] at heq
      · exact Prod.ext (ohAct_injective h heq.1) (ohAct_injective h heq.2)
      · exfalso
        have e1 := ohAct_injective h heq.1
        have e2 := ohAct_injective h heq.2
        have h1 := ha.2.1; have h2 := hb.2.1; rw [e1, e2] at h1; omega
      · exfalso
        have e1 := ohAct_injective h heq.1
        have e2 := ohAct_injective h heq.2
        have h1 := ha.2.1; have h2 := hb.2.1; rw [← e1, ← e2] at h2; omega
      · exact Prod.ext (ohAct_injective h heq.2) (ohAct_injective h heq.1)
    · intro cd hcd
      simp only [Finset.mem_filter, Finset.mem_product, actS, Finset.mem_image] at hcd
      obtain ⟨⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩, h1, h2⟩ := hcd
      rw [← hfa, ← hfb] at h1 h2
      have hne : modeIndex a ≠ modeIndex b := fun he => by
        have := modeIndex_injective he; subst this; exact lt_irrefl _ h1
      rcases lt_or_gt_of_ne hne with hab | hba
      · refine ⟨(a, b), ?_, by dsimp only; rw [if_pos h1, hfa, hfb]⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha, hb⟩, hab, Or.inl ⟨h1, h2⟩⟩
      · refine ⟨(b, a), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hb, ha⟩, hba, Or.inr ⟨h1, h2⟩⟩
        · have : ¬ modeIndex (ohAct h b) < modeIndex (ohAct h a) := by omega
          dsimp only; rw [if_neg this, hfa, hfb]
  rw [hcard_g2]
  apply neg_one_pow_card_xor (S ×ˢ S)
  intro ab _
  have hne_g : ab.1 ≠ ab.2 → modeIndex (ohAct g (ohAct h ab.1)) ≠ modeIndex (ohAct g (ohAct h ab.2)) :=
    fun hne he => hne (ohAct_injective h (ohAct_injective g (modeIndex_injective he)))
  have hne_h : ab.1 ≠ ab.2 → modeIndex (ohAct h ab.1) ≠ modeIndex (ohAct h ab.2) :=
    fun hne he => hne (ohAct_injective h (modeIndex_injective he))
  simp_rw [ohAct_mul]
  constructor
  · rintro ⟨hab, hgh⟩
    have hne : ab.1 ≠ ab.2 := fun he => by rw [he] at hab; exact lt_irrefl _ hab
    have hg' := hne_g hne; have hh' := hne_h hne
    rcases lt_or_gt_of_ne hh' with hlt | hgt
    · left; exact ⟨⟨hab, Or.inl ⟨hlt, hgh⟩⟩, by intro ⟨_, hc⟩; omega⟩
    · right; exact ⟨by rintro ⟨_, hc⟩; rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega, ⟨hab, hgt⟩⟩
  · rintro (⟨⟨hab, hc⟩, hnq⟩ | ⟨hnp, ⟨hab, hgt⟩⟩)
    · rcases hc with ⟨_, hg⟩ | ⟨hgt, _⟩
      · exact ⟨hab, hg⟩
      · exact absurd ⟨hab, hgt⟩ hnq
    · have hne : ab.1 ≠ ab.2 := fun he => by rw [he] at hab; exact lt_irrefl _ hab
      have hg' := hne_g hne
      refine ⟨hab, ?_⟩
      rcases lt_or_gt_of_ne hg' with hlt | hgt2
      · exfalso; exact hnp ⟨hab, Or.inr ⟨hgt, hlt⟩⟩
      · exact hgt2

lemma permSign_removeSign_cocycle (g : Fin 48) {S : Finset Mode} {p : Mode} (hp : p ∈ S) :
    permSign g S * removeSign (actS g S) (ohAct g p) =
      permSign g (S.erase p) * removeSign S p := by
  unfold permSign removeSign
  rw [← pow_add, ← pow_add]
  apply neg_one_pow_eq_of_mod_two
  set R := S.erase p
  set inv := fun ab : Mode × Mode =>
    modeIndex ab.1 < modeIndex ab.2 ∧ modeIndex (ohAct g ab.2) < modeIndex (ohAct g ab.1)
  have hpart : ((S ×ˢ S).filter inv).card =
      ((R ×ˢ R).filter inv).card +
      (R.filter fun a => modeIndex a < modeIndex p ∧ modeIndex (ohAct g p) < modeIndex (ohAct g a)).card +
      (R.filter fun b => modeIndex p < modeIndex b ∧ modeIndex (ohAct g b) < modeIndex (ohAct g p)).card := by
    set A := (R ×ˢ R).filter inv
    set B := (R.filter fun a => modeIndex a < modeIndex p ∧ modeIndex (ohAct g p) < modeIndex (ohAct g a)).image (fun a => (a, p))
    set C := (R.filter fun b => modeIndex p < modeIndex b ∧ modeIndex (ohAct g b) < modeIndex (ohAct g p)).image (fun b => (p, b))
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro ab h1 h2
      simp only [B, C, Finset.mem_image, Finset.mem_filter] at h1 h2
      obtain ⟨a, ⟨ha, _⟩, rfl⟩ := h1; obtain ⟨b, _, he⟩ := h2
      have hpa : p = a := (Prod.mk.inj he).1
      have ha' : a ∈ S.erase p := ha
      rw [hpa] at ha'; exact Finset.notMem_erase a S ha'
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro ab h1 h2
      simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h1 h2
      obtain ⟨a, _, rfl⟩ := h2; exact (Finset.notMem_erase p S) h1.1.2
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro ab h1 h2
      simp only [A, C, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h1 h2
      obtain ⟨b, _, rfl⟩ := h2; exact (Finset.notMem_erase p S) h1.1.1
    have heq : (S ×ˢ S).filter inv = A ∪ (B ∪ C) := by
      ext ⟨a, b⟩
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Prod.mk.injEq, inv, R, Finset.mem_erase]
      constructor
      · rintro ⟨⟨ha, hb⟩, h1, h2⟩
        by_cases hap : a = p
        · subst hap; right; right; exact ⟨b, ⟨⟨fun h => by subst h; exact lt_irrefl _ h1, hb⟩, h1, h2⟩, rfl, rfl⟩
        · by_cases hbp : b = p
          · subst hbp; right; left; exact ⟨a, ⟨⟨hap, ha⟩, h1, h2⟩, rfl, rfl⟩
          · left; exact ⟨⟨⟨hap, ha⟩, ⟨hbp, hb⟩⟩, h1, h2⟩
      · rintro (⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, h1, h2⟩ | ⟨x, ⟨⟨_, hx⟩, h1, h2⟩, rfl, rfl⟩ | ⟨x, ⟨⟨_, hx⟩, h1, h2⟩, rfl, rfl⟩)
        · exact ⟨⟨ha, hb⟩, h1, h2⟩
        · exact ⟨⟨hx, hp⟩, h1, h2⟩
        · exact ⟨⟨hp, hx⟩, h1, h2⟩
    have hcB : B.card = (R.filter fun a => modeIndex a < modeIndex p ∧ modeIndex (ohAct g p) < modeIndex (ohAct g a)).card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    have hcC : C.card = (R.filter fun b => modeIndex p < modeIndex b ∧ modeIndex (ohAct g b) < modeIndex (ohAct g p)).card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
        Finset.card_union_of_disjoint hBC, hcB, hcC]; omega
  have hgp : ((actS g S).filter fun j => modeIndex j < modeIndex (ohAct g p)).card =
      (R.filter fun a => modeIndex (ohAct g a) < modeIndex (ohAct g p)).card := by
    symm; apply Finset.card_bij (fun a _ => ohAct g a)
    · intro a ha; simp only [Finset.mem_filter, actS, Finset.mem_image, R, Finset.mem_erase] at ha ⊢
      exact ⟨⟨a, ha.1.2, rfl⟩, ha.2⟩
    · intro a _ b _ h; exact ohAct_injective g h
    · intro j hj; simp only [Finset.mem_filter, actS, Finset.mem_image, R, Finset.mem_erase] at hj ⊢
      obtain ⟨⟨a, ha, rfl⟩, hlt⟩ := hj
      exact ⟨a, ⟨⟨fun h => by subst h; exact lt_irrefl _ hlt, ha⟩, hlt⟩, rfl⟩
  have hpS : (S.filter fun j => modeIndex j < modeIndex p).card =
      (R.filter fun a => modeIndex a < modeIndex p).card := by
    congr 1; ext a; simp only [Finset.mem_filter, R, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hlt⟩; exact ⟨⟨fun h => by subst h; exact lt_irrefl _ hlt, ha⟩, hlt⟩
    · rintro ⟨⟨_, ha⟩, hlt⟩; exact ⟨ha, hlt⟩
  have hsplit1 : (R.filter fun a => modeIndex a < modeIndex p).card =
      (R.filter fun a => modeIndex a < modeIndex p ∧ modeIndex (ohAct g a) < modeIndex (ohAct g p)).card +
      (R.filter fun a => modeIndex a < modeIndex p ∧ modeIndex (ohAct g p) < modeIndex (ohAct g a)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, R, Finset.mem_erase]
      constructor
      · rintro ⟨ha, hlt⟩
        have hne : modeIndex (ohAct g a) ≠ modeIndex (ohAct g p) := fun h =>
          ha.1 (ohAct_injective g (modeIndex_injective h))
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact Or.inl ⟨ha, hlt, h1⟩
        · exact Or.inr ⟨ha, hlt, h2⟩
      · rintro (⟨ha, hlt, _⟩ | ⟨ha, hlt, _⟩) <;> exact ⟨ha, hlt⟩
    · rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  have hsplit2 : (R.filter fun a => modeIndex (ohAct g a) < modeIndex (ohAct g p)).card =
      (R.filter fun a => modeIndex a < modeIndex p ∧ modeIndex (ohAct g a) < modeIndex (ohAct g p)).card +
      (R.filter fun a => modeIndex p < modeIndex a ∧ modeIndex (ohAct g a) < modeIndex (ohAct g p)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, R, Finset.mem_erase]
      constructor
      · rintro ⟨ha, hlt⟩
        have hne : modeIndex a ≠ modeIndex p := fun h => ha.1 (modeIndex_injective h)
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact Or.inl ⟨ha, h1, hlt⟩
        · exact Or.inr ⟨ha, h2, hlt⟩
      · rintro (⟨ha, _, hlt⟩ | ⟨ha, _, hlt⟩) <;> exact ⟨ha, hlt⟩
    · rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  rw [hpart, hgp, hpS, hsplit1, hsplit2]
  change (((R ×ˢ R).filter inv).card +
      (R.filter fun a => modeIndex a < modeIndex p ∧ modeIndex (ohAct g p) < modeIndex (ohAct g a)).card +
      (R.filter fun b => modeIndex p < modeIndex b ∧ modeIndex (ohAct g b) < modeIndex (ohAct g p)).card +
      ((R.filter fun a => modeIndex a < modeIndex p ∧ modeIndex (ohAct g a) < modeIndex (ohAct g p)).card +
       (R.filter fun b => modeIndex p < modeIndex b ∧ modeIndex (ohAct g b) < modeIndex (ohAct g p)).card)) % 2 =
      (((R ×ˢ R).filter inv).card +
       ((R.filter fun a => modeIndex a < modeIndex p ∧ modeIndex (ohAct g a) < modeIndex (ohAct g p)).card +
        (R.filter fun a => modeIndex a < modeIndex p ∧ modeIndex (ohAct g p) < modeIndex (ohAct g a)).card)) % 2
  omega

lemma invFrom_eq_card : ∀ (x : ℕ) (ys : List ℕ),
    FastM.invFrom x ys = (ys.filter (fun y => decide (y < x))).length
  | _, [] => rfl
  | x, y :: ys => by
    rw [FastM.invFrom, List.filter_cons, invFrom_eq_card x ys]
    by_cases hlt : y < x
    · have hblt : Nat.blt y x = true := by rw [Nat.blt_eq]; exact hlt
      simp only [hblt, decide_eq_true hlt, ite_true, List.length_cons]; omega
    · have hblt : Nat.blt y x = false := by cases h : Nat.blt y x <;> [rfl; exact absurd (Nat.blt_eq.mp h) hlt]
      rw [hblt]; simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, zero_add]

lemma permSign_eq_permSignM (g : Fin 48) {xs : List ℕ}
    (hs : xs.Pairwise (· < ·)) (hlt : ∀ x ∈ xs, x < 27) :
    permSign g (modeOfList xs) = (FastM.permSignM g.val xs : ℝ) := by
  unfold permSign FastM.permSignM
  have hinv_eq : ∀ (ys : List ℕ), ys.Pairwise (· < ·) → (∀ y ∈ ys, y < 27) →
      ((modeOfList ys ×ˢ modeOfList ys).filter fun ab =>
        modeIndex ab.1 < modeIndex ab.2 ∧ modeIndex (ohAct g ab.2) < modeIndex (ohAct g ab.1)).card =
      FastM.invList (ys.map (FastM.ohNatM g.val)) := by
    intro ys; induction ys with
    | nil => intro _ _; simp [modeOfList, FastM.invList]
    | cons x rest ih =>
      intro hps hrlt
      rw [List.pairwise_cons] at hps
      have hxlt : x < 27 := hrlt x (List.mem_cons_self ..)
      have hrest_lt : ∀ y ∈ rest, y < 27 := fun y hy => hrlt y (List.mem_cons_of_mem _ hy)
      have hms : modeOfList (x :: rest) = insert (modeOfNat x) (modeOfList rest) := by
        simp [modeOfList]
      have hx_not : modeOfNat x ∉ modeOfList rest := by
        simp only [modeOfList, List.mem_toFinset, List.mem_map]; rintro ⟨y, hy, he⟩
        have := modeOfNat_injOn (hrest_lt y hy) hxlt he; exact lt_irrefl y (this ▸ hps.1 y hy)
      rw [hms, List.map_cons, FastM.invList]
      set inv := fun ab : Mode × Mode =>
        modeIndex ab.1 < modeIndex ab.2 ∧ modeIndex (ohAct g ab.2) < modeIndex (ohAct g ab.1)
      have hpart : ((insert (modeOfNat x) (modeOfList rest) ×ˢ insert (modeOfNat x) (modeOfList rest)).filter inv).card =
          ((modeOfList rest ×ˢ modeOfList rest).filter inv).card +
          ((modeOfList rest).filter fun b => modeIndex (ohAct g b) < modeIndex (ohAct g (modeOfNat x))).card := by
        set A := (modeOfList rest ×ˢ modeOfList rest).filter inv
        set B := ((modeOfList rest).filter fun b => modeIndex (ohAct g b) < modeIndex (ohAct g (modeOfNat x))).image (fun b => (modeOfNat x, b))
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]; intro ab h1 h2
          simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h1 h2
          obtain ⟨b, _, rfl⟩ := h2; exact hx_not h1.1.1
        have heq : (insert (modeOfNat x) (modeOfList rest) ×ˢ insert (modeOfNat x) (modeOfList rest)).filter inv = A ∪ B := by
          ext ⟨a, b⟩
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_image, Prod.mk.injEq, inv]
          constructor
          · rintro ⟨⟨rfl | ha, rfl | hb⟩, h1, h2⟩
            · exact absurd h1 (lt_irrefl _)
            · exact Or.inr ⟨b, ⟨hb, h2⟩, rfl, rfl⟩
            · exfalso
              simp only [modeOfList, List.mem_toFinset, List.mem_map] at ha
              obtain ⟨y, hy, rfl⟩ := ha
              rw [modeIndex_modeOfNat (hrest_lt y hy), modeIndex_modeOfNat hxlt] at h1
              have := hps.1 y hy; omega
            · exact Or.inl ⟨⟨ha, hb⟩, h1, h2⟩
          · rintro (⟨⟨ha, hb⟩, h1, h2⟩ | ⟨y, ⟨hy, h2⟩, rfl, rfl⟩)
            · exact ⟨⟨Or.inr ha, Or.inr hb⟩, h1, h2⟩
            · refine ⟨⟨Or.inl rfl, Or.inr hy⟩, ?_, h2⟩
              simp only [modeOfList, List.mem_toFinset, List.mem_map] at hy
              obtain ⟨z, hz, rfl⟩ := hy
              rw [modeIndex_modeOfNat hxlt, modeIndex_modeOfNat (hrest_lt z hz)]
              exact hps.1 z hz
        rw [heq, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      rw [hpart, ih hps.2 hrest_lt, invFrom_eq_card, Nat.add_comm]
      congr 1
      have hnd_r : rest.Nodup := list_nodup_of_lt hps.2
      rw [List.filter_map, List.length_map]
      have hset : ((modeOfList rest).filter fun b => modeIndex (ohAct g b) < modeIndex (ohAct g (modeOfNat x))) =
          ((rest.filter (fun y => decide (FastM.ohNatM g.val y < FastM.ohNatM g.val x))).map modeOfNat).toFinset := by
        ext m; simp only [Finset.mem_filter, modeOfList, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hm⟩
          rw [modeIndex_ohAct, modeIndex_ohAct, modeIndex_modeOfNat (hrest_lt y hy), modeIndex_modeOfNat hxlt] at hm
          exact ⟨y, ⟨hy, hm⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hm⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, by
            rw [modeIndex_ohAct, modeIndex_ohAct, modeIndex_modeOfNat (hrest_lt y hy), modeIndex_modeOfNat hxlt]; exact hm⟩
      have hnd2 : ((rest.filter (fun y => decide (FastM.ohNatM g.val y < FastM.ohNatM g.val x))).map modeOfNat).Nodup :=
        (hnd_r.filter _).map_on (fun a ha b hb he =>
          modeOfNat_injOn (hrest_lt a (List.mem_of_mem_filter ha)) (hrest_lt b (List.mem_of_mem_filter hb)) he)
      rw [hset, List.toFinset_card_of_nodup hnd2, List.length_map]; rfl
  rw [hinv_eq xs hs hlt]
  cases hm : FastM.invList (xs.map (FastM.ohNatM g.val)) % 2 with
  | zero =>
    change (-1 : ℝ) ^ FastM.invList (xs.map (FastM.ohNatM g.val)) = ((1 : ℤ) : ℝ)
    rw [Int.cast_one, ← Nat.div_add_mod (FastM.invList (xs.map (FastM.ohNatM g.val))) 2, hm, add_zero, pow_mul]; norm_num
  | succ m =>
    have hm1 : FastM.invList (xs.map (FastM.ohNatM g.val)) % 2 = 1 := by omega
    change (-1 : ℝ) ^ FastM.invList (xs.map (FastM.ohNatM g.val)) = ((-1 : ℤ) : ℝ)
    rw [Int.cast_neg, Int.cast_one, ← Nat.div_add_mod (FastM.invList (xs.map (FastM.ohNatM g.val))) 2, hm1, pow_add, pow_mul]; norm_num

def chi (g : Fin 48) : ℝ := permSign g fermiSea

lemma chi_eq_chiM (g : Fin 48) : chi g = (FastM.chiM g.val : ℝ) := by
  have hg := all_rangeM t_checkOhGroup g.isLt
  simp only [Bool.and_eq_true] at hg
  have hchi := intBeq_eq_true hg.1.2
  unfold chi; rw [fermiSea_eq_ofList, permSign_eq_permSignM g (by decide) (by decide)]
  exact_mod_cast hchi.symm

lemma chi_sq (g : Fin 48) : chi g ^ 2 = 1 := permSign_sq g fermiSea

lemma chi_mul (g h : Fin 48) : chi (ohMul g h) = chi g * chi h := by
  unfold chi; rw [permSign_mul, actS_fermiSea]

lemma chi_one : chi 0 = 1 := permSign_one fermiSea

lemma chi_inv (g : Fin 48) : chi (ohInv g) = chi g := by
  have := chi_mul (ohInv g) g
  rw [ohMul_inv_left, chi_one] at this
  have hsq := chi_sq g
  calc chi (ohInv g) = chi (ohInv g) * chi g ^ 2 := by rw [hsq, mul_one]
    _ = (chi (ohInv g) * chi g) * chi g := by ring
    _ = chi g := by rw [← this, one_mul]

lemma permSign_inv (g : Fin 48) (S : Finset Mode) :
    permSign (ohInv g) (actS g S) = permSign g S := by
  have := permSign_mul (ohInv g) g S
  rw [ohMul_inv_left, permSign_one] at this
  have hsq := permSign_sq g S
  calc permSign (ohInv g) (actS g S) = permSign (ohInv g) (actS g S) * permSign g S ^ 2 := by rw [hsq, mul_one]
    _ = (permSign (ohInv g) (actS g S) * permSign g S) * permSign g S := by ring
    _ = permSign g S := by rw [← this, one_mul]

-- 4. `permS0` and `fiveInv` averaging lemma
def permS0 (g : Fin 48) (i : Fin 7) : Fin 7 :=
  ⟨FastM.ohS0PosM g.val i.val, by
    have hg := all_rangeM t_checkOhGroup g.isLt
    simp only [Bool.and_eq_true] at hg
    have hi := all_rangeM hg.2 i.isLt
    simp only [Bool.and_eq_true, Nat.blt_eq] at hi
    exact hi.1⟩

lemma s0At_eq_s0Nats (i : Fin 7) : FastM.s0At i.val = s0Nats.getD i.val 0 := by
  fin_cases i <;> rfl

lemma s0Mode_permS0 (g : Fin 48) (i : Fin 7) : s0Mode (permS0 g i) = ohAct g (s0Mode i) := by
  have hg := all_rangeM t_checkOhGroup g.isLt
  simp only [Bool.and_eq_true] at hg
  have hi := all_rangeM hg.2 i.isLt
  simp only [Bool.and_eq_true, Nat.beq_eq] at hi
  unfold s0Mode permS0
  rw [← s0At_eq_s0Nats ⟨FastM.ohS0PosM g.val i.val, (permS0 g i).isLt⟩, ← s0At_eq_s0Nats i]
  dsimp only
  rw [ohAct_modeOfNat g (by have := s0Nats_lt i; rwa [← s0At_eq_s0Nats i] at this)]
  exact congrArg modeOfNat hi.2

lemma permS0_inj (g : Fin 48) : Function.Injective (permS0 g) := fun a b h => by
  have := congrArg s0Mode h; rw [s0Mode_permS0, s0Mode_permS0] at this
  exact s0Mode_inj (ohAct_injective g this)

noncomputable def permS0Equiv (g : Fin 48) : Fin 7 ≃ Fin 7 :=
  Equiv.ofBijective (permS0 g) (Finite.injective_iff_bijective.mp (permS0_inj g))

def fiveInvOf (v : Fin 7 → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let s := v 0 + v 1 + v 2 + v 4 + v 5 + v 6
  let sq := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2
  let op := 2 * (v 0 * v 6 + v 1 * v 5 + v 2 * v 4)
  (v 3 ^ 2, v 3 * s, sq, op, s ^ 2 - sq - op)

noncomputable def fiveInvQuad (fv : ℝ × ℝ × ℝ × ℝ × ℝ) (φ : Fin 7 → ℝ) : ℝ :=
  let (c0, c1, c2, c3, c4) := fv
  c0 * φ 3 ^ 2 +
  2 * (c1 / 6) * φ 3 * (φ 0 + φ 1 + φ 2 + φ 4 + φ 5 + φ 6) +
  (c2 / 6) * (φ 0 ^ 2 + φ 1 ^ 2 + φ 2 ^ 2 + φ 4 ^ 2 + φ 5 ^ 2 + φ 6 ^ 2) +
  2 * (c3 / 6) * (φ 0 * φ 6 + φ 1 * φ 5 + φ 2 * φ 4) +
  2 * (c4 / 24) * ((φ 0 + φ 6) * (φ 1 + φ 5) + (φ 0 + φ 6) * (φ 2 + φ 4) + (φ 1 + φ 5) * (φ 2 + φ 4))

lemma ohS0_pair_class_count (a b i j : Fin 7) :
    ((Finset.univ : Finset (Fin 48)).filter fun g => permS0 g a = i ∧ permS0 g b = j).card =
    (let cls (x y : ℕ) : ℕ :=
      if x = 3 ∧ y = 3 then 0 else if x = 3 then 1 else if y = 3 then 2
      else if x = y then 3 else if x + y = 6 then 4 else 5
     if cls a.val b.val = cls i.val j.val then
       match cls a.val b.val with | 0 => 48 | 1 => 8 | 2 => 8 | 3 => 8 | 4 => 8 | _ => 2
     else 0) := by
  -- Use `t_checkFiveInvAvg`: each `(a, b)` maps to its class rep via some `h`, so `g ↦ g * h⁻¹` preserves counts!
  have hcheck := t_checkFiveInvAvg
  unfold FastM.checkFiveInvAvg at hcheck
  simp only [Bool.and_eq_true] at hcheck
  have hrep : ∀ (ra rb : Fin 7), (ra.val = 3 ∧ rb.val = 3) ∨ (ra.val = 3 ∧ rb.val = 0) ∨
      (ra.val = 0 ∧ rb.val = 3) ∨ (ra.val = 0 ∧ rb.val = 0) ∨ (ra.val = 0 ∧ rb.val = 6) ∨
      (ra.val = 0 ∧ rb.val = 1) →
      ∀ (i' j' : Fin 7),
      ((Finset.univ : Finset (Fin 48)).filter fun g => permS0 g ra = i' ∧ permS0 g rb = j').card =
      (let cls (x y : ℕ) : ℕ :=
        if x = 3 ∧ y = 3 then 0 else if x = 3 then 1 else if y = 3 then 2
        else if x = y then 3 else if x + y = 6 then 4 else 5
       if cls ra.val rb.val = cls i'.val j'.val then
         match cls ra.val rb.val with | 0 => 48 | 1 => 8 | 2 => 8 | 3 => 8 | 4 => 8 | _ => 2
       else 0) := by
    intro ra rb hcase i' j'
    have hfold : ∀ (p : ℕ → Bool),
        (FastM.rangeM 48).foldl (fun acc g => match p g with | true => acc + 1 | false => acc) 0 =
        ((FastM.rangeM 48).filter p).length := fun p => by
      have hgen : ∀ (l : List ℕ) (acc : ℕ),
          l.foldl (fun a g => match p g with | true => a + 1 | false => a) acc =
          acc + (l.filter p).length := fun l => by
        induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, List.filter_cons]
          cases p x <;> simp [ih] <;> omega
      rw [hgen]; simp
    have hcnt_eq : ((Finset.univ : Finset (Fin 48)).filter fun g => permS0 g ra = i' ∧ permS0 g rb = j').card =
        (FastM.rangeM 48).foldl (fun acc g =>
          match Nat.beq (FastM.ohS0PosM g ra.val) i'.val && Nat.beq (FastM.ohS0PosM g rb.val) j'.val with
          | true => acc + 1 | false => acc) 0 := by
      rw [hfold]
      have hbij : ((FastM.rangeM 48).filter fun g =>
          Nat.beq (FastM.ohS0PosM g ra.val) i'.val && Nat.beq (FastM.ohS0PosM g rb.val) j'.val).toFinset =
          (((Finset.univ : Finset (Fin 48)).filter fun g => permS0 g ra = i' ∧ permS0 g rb = j').image Fin.val) := by
        ext k; simp only [List.mem_toFinset, List.mem_filter, mem_rangeM, Bool.and_eq_true, Nat.beq_eq,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hk, h1, h2⟩; exact ⟨⟨k, hk⟩, ⟨Fin.ext h1, Fin.ext h2⟩, rfl⟩
        · rintro ⟨g, ⟨h1, h2⟩, rfl⟩; exact ⟨g.isLt, congrArg Fin.val h1, congrArg Fin.val h2⟩
      rw [← List.toFinset_card_of_nodup ((rangeM_nodup 48).filter _), hbij,
          Finset.card_image_of_injective _ Fin.val_injective]
    rw [hcnt_eq, hfold]
    have hbeq_f : ∀ u v : ℕ, Nat.beq u v = false ↔ u ≠ v := fun u v => by
      constructor
      · intro hf he; rw [Nat.beq_eq.mpr he] at hf; cases hf
      · intro hne; cases hb : Nat.beq u v <;> [rfl; exact absurd (Nat.beq_eq.mp hb) hne]
    have hcls_beq : ∀ x y : ℕ,
        (match Nat.beq x 3, Nat.beq y 3 with
         | true, true => (0 : ℕ) | true, false => 1 | false, true => 2
         | false, false => match Nat.beq x y, Nat.beq (x + y) 6 with
           | true, _ => 3 | false, true => 4 | false, false => 5) =
        (if x = 3 ∧ y = 3 then 0 else if x = 3 then 1 else if y = 3 then 2
         else if x = y then 3 else if x + y = 6 then 4 else 5) := fun x y => by
      cases hb1 : Nat.beq x 3 <;> cases hb2 : Nat.beq y 3 <;>
        cases hb3 : Nat.beq x y <;> cases hb4 : Nat.beq (x + y) 6 <;>
        simp only [Nat.beq_eq, hbeq_f] at hb1 hb2 hb3 hb4 <;>
        first | omega | (simp [hb1, hb2, hb3, hb4]; try omega)
    have hfinish : ∀ {x y : ℕ},
        Nat.beq ((FastM.rangeM 48).foldl (fun acc g =>
          match Nat.beq (FastM.ohS0PosM g x) i'.val && Nat.beq (FastM.ohS0PosM g y) j'.val with
          | true => acc + 1 | false => acc) 0)
          (match Nat.beq (match Nat.beq i'.val 3, Nat.beq j'.val 3 with
            | true, true => 0 | true, false => 1 | false, true => 2
            | false, false => match Nat.beq i'.val j'.val, Nat.beq (i'.val + j'.val) 6 with
              | true, _ => 3 | false, true => 4 | false, false => 5)
            (match Nat.beq x 3, Nat.beq y 3 with
            | true, true => 0 | true, false => 1 | false, true => 2
            | false, false => match Nat.beq x y, Nat.beq (x + y) 6 with
              | true, _ => 3 | false, true => 4 | false, false => 5) with
           | true => match (match Nat.beq x 3, Nat.beq y 3 with
              | true, true => 0 | true, false => 1 | false, true => 2
              | false, false => match Nat.beq x y, Nat.beq (x + y) 6 with
                | true, _ => 3 | false, true => 4 | false, false => 5) with
              | 0 => 48 | 1 => 8 | 2 => 8 | 3 => 8 | 4 => 8 | _ => 2
           | false => 0) = true →
        ra.val = x → rb.val = y →
        ((FastM.rangeM 48).filter fun g =>
          Nat.beq (FastM.ohS0PosM g ra.val) i'.val && Nat.beq (FastM.ohS0PosM g rb.val) j'.val).length =
        (if (if ra.val = 3 ∧ rb.val = 3 then 0 else if ra.val = 3 then 1 else if rb.val = 3 then 2
             else if ra.val = rb.val then 3 else if ra.val + rb.val = 6 then 4 else 5) =
            (if i'.val = 3 ∧ j'.val = 3 then 0 else if i'.val = 3 then 1 else if j'.val = 3 then 2
             else if i'.val = j'.val then 3 else if i'.val + j'.val = 6 then 4 else 5) then
          match (if ra.val = 3 ∧ rb.val = 3 then 0 else if ra.val = 3 then 1 else if rb.val = 3 then 2
                 else if ra.val = rb.val then 3 else if ra.val + rb.val = 6 then 4 else 5) with
          | 0 => 48 | 1 => 8 | 2 => 8 | 3 => 8 | 4 => 8 | _ => 2
        else 0) := by
      intro x y hok h1 h2
      rw [← h1, ← h2] at hok
      rw [hfold, Nat.beq_eq, hcls_beq, hcls_beq] at hok
      rw [hok]
      set cr := if ra.val = 3 ∧ rb.val = 3 then 0 else if ra.val = 3 then 1 else if rb.val = 3 then 2
                else if ra.val = rb.val then 3 else if ra.val + rb.val = 6 then 4 else 5
      set ci := if i'.val = 3 ∧ j'.val = 3 then 0 else if i'.val = 3 then 1 else if j'.val = 3 then 2
                else if i'.val = j'.val then 3 else if i'.val + j'.val = 6 then 4 else 5
      by_cases hcc : cr = ci
      · have hb : Nat.beq ci cr = true := Nat.beq_eq.mpr hcc.symm
        simp [hb, hcc]
      · have hb : Nat.beq ci cr = false := (hbeq_f ci cr).mpr (Ne.symm hcc)
        simp [hb, hcc]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hfinish (all_rangeM (all_rangeM hcheck.1.1.1.1.1.1 i'.isLt) j'.isLt) h1 h2
    · exact hfinish (all_rangeM (all_rangeM hcheck.1.1.1.1.1.2 i'.isLt) j'.isLt) h1 h2
    · exact hfinish (all_rangeM (all_rangeM hcheck.1.1.1.1.2 i'.isLt) j'.isLt) h1 h2
    · exact hfinish (all_rangeM (all_rangeM hcheck.1.1.1.2 i'.isLt) j'.isLt) h1 h2
    · exact hfinish (all_rangeM (all_rangeM hcheck.1.1.2 i'.isLt) j'.isLt) h1 h2
    · exact hfinish (all_rangeM (all_rangeM hcheck.1.2 i'.isLt) j'.isLt) h1 h2
  -- Find `h` mapping `(a, b)` to its canonical rep `(ra, rb)`:
  have hany := all_rangeM (all_rangeM hcheck.2 a.isLt) b.isLt
  obtain ⟨hv, hltv, hmatch⟩ := any_rangeM hany
  set hvF : Fin 48 := ⟨hv, hltv⟩
  have hperm_mul : ∀ g h x, permS0 (ohMul g h) x = permS0 g (permS0 h x) := fun g h x => by
    apply s0Mode_inj; simp only [s0Mode_permS0, ohAct_mul]
  have hshift : ∀ (h : Fin 48),
      ((Finset.univ : Finset (Fin 48)).filter fun g => permS0 g a = i ∧ permS0 g b = j).card =
      ((Finset.univ : Finset (Fin 48)).filter fun g => permS0 g (permS0 h a) = i ∧ permS0 g (permS0 h b) = j).card := by
    intro h; symm
    apply Finset.card_bij (fun g _ => ohMul g h)
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨by rw [hperm_mul, hg.1], by rw [hperm_mul, hg.2]⟩
    · intro g1 _ g2 _ he; exact (ohMulRightEquiv h).injective he
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      refine ⟨ohMul g (ohInv h), ⟨?_, ?_⟩, by rw [ohMul_assoc, ohMul_inv_left, ohMul_one]⟩
      · rw [hperm_mul, ← hperm_mul (ohInv h) h, ohMul_inv_left]
        have h1 : permS0 0 a = a := s0Mode_inj (by rw [s0Mode_permS0, ohAct_one])
        rw [h1, hg.1]
      · rw [hperm_mul, ← hperm_mul (ohInv h) h, ohMul_inv_left]
        have h1 : permS0 0 b = b := s0Mode_inj (by rw [s0Mode_permS0, ohAct_one])
        rw [h1, hg.2]
  rw [hshift hvF]
  have ha' : (permS0 hvF a).val = FastM.ohS0PosM hv a.val := rfl
  have hb' : (permS0 hvF b).val = FastM.ohS0PosM hv b.val := rfl
  have hbeq_f2 : ∀ u v : ℕ, Nat.beq u v = false ↔ u ≠ v := fun u v => by
    constructor
    · intro hf he; rw [Nat.beq_eq.mpr he] at hf; cases hf
    · intro hne; cases hb : Nat.beq u v <;> [rfl; exact absurd (Nat.beq_eq.mp hb) hne]
  cases hb1 : Nat.beq a.val 3 <;> cases hb2 : Nat.beq b.val 3 <;>
    cases hb3 : Nat.beq a.val b.val <;> cases hb4 : Nat.beq (a.val + b.val) 6 <;>
    (try simp only [hb1, hb2, hb3, hb4] at hmatch) <;>
    simp only [Nat.beq_eq, hbeq_f2] at hb1 hb2 hb3 hb4
  all_goals first
    | omega
    | (simp only [Bool.and_eq_true, Nat.beq_eq, ← ha', ← hb'] at hmatch
       first
       | (have := hrep (permS0 hvF a) (permS0 hvF b) (Or.inl ⟨hmatch.1, hmatch.2⟩) i j; simpa [hb1, hb2, hb3, hb4, hmatch.1, hmatch.2] using this)
       | (have := hrep (permS0 hvF a) (permS0 hvF b) (Or.inr (Or.inl ⟨hmatch.1, hmatch.2⟩)) i j; simpa [hb1, hb2, hb3, hb4, hmatch.1, hmatch.2] using this)
       | (have := hrep (permS0 hvF a) (permS0 hvF b) (Or.inr (Or.inr (Or.inl ⟨hmatch.1, hmatch.2⟩))) i j; simpa [hb1, hb2, hb3, hb4, hmatch.1, hmatch.2] using this)
       | (have := hrep (permS0 hvF a) (permS0 hvF b) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hmatch.1, hmatch.2⟩)))) i j; simpa [hb1, hb2, hb3, hb4, hmatch.1, hmatch.2] using this)
       | (have := hrep (permS0 hvF a) (permS0 hvF b) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hmatch.1, hmatch.2⟩))))) i j; simpa [hb1, hb2, hb3, hb4, hmatch.1, hmatch.2] using this)
       | (have := hrep (permS0 hvF a) (permS0 hvF b) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hmatch.1, hmatch.2⟩))))) i j; simpa [hb1, hb2, hb3, hb4, hmatch.1, hmatch.2] using this))

lemma fiveInv_avg_eq (v φ : Fin 7 → ℝ) :
    ∑ g : Fin 48, (∑ i : Fin 7, v i * φ (permS0 g i)) ^ 2 = 48 * fiveInvQuad (fiveInvOf v) φ := by
  have hexp : ∑ g : Fin 48, (∑ i : Fin 7, v i * φ (permS0 g i)) ^ 2 =
      ∑ a : Fin 7, ∑ b : Fin 7, v a * v b *
        ∑ i : Fin 7, ∑ j : Fin 7,
          (((Finset.univ : Finset (Fin 48)).filter fun g => permS0 g a = i ∧ permS0 g b = j).card : ℝ) *
          (φ i * φ j) := by
    have h1 : ∀ g : Fin 48, (∑ a : Fin 7, v a * φ (permS0 g a)) ^ 2 =
        ∑ a : Fin 7, ∑ b : Fin 7, v a * v b *
          ∑ i : Fin 7, ∑ j : Fin 7,
            if permS0 g a = i ∧ permS0 g b = j then φ i * φ j else 0 := by
      intro g; rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
      trans v a * v b * (∑ i : Fin 7, if i = permS0 g a then (∑ j : Fin 7, if j = permS0 g b then φ i * φ j else 0) else 0)
      · simp [Finset.sum_ite_eq']; ring
      · congr 1; apply Finset.sum_congr rfl; intro i _; by_cases h1 : permS0 g a = i
        · simp only [h1, ite_true, true_and]; apply Finset.sum_congr rfl; intro j _
          by_cases h2 : permS0 g b = j
          · simp [h2]
          · simp [h2, Ne.symm h2]
        · simp [h1, Ne.symm h1]
    simp_rw [h1]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  let cls (x y : ℕ) : ℕ :=
    if x = 3 ∧ y = 3 then 0 else if x = 3 then 1 else if y = 3 then 2
    else if x = y then 3 else if x + y = 6 then 4 else 5
  let clsSum (c : ℕ) : ℝ :=
    match c with
    | 0 => 48 * φ 3 ^ 2
    | 1 => 8 * φ 3 * (φ 0 + φ 1 + φ 2 + φ 4 + φ 5 + φ 6)
    | 2 => 8 * φ 3 * (φ 0 + φ 1 + φ 2 + φ 4 + φ 5 + φ 6)
    | 3 => 8 * (φ 0 ^ 2 + φ 1 ^ 2 + φ 2 ^ 2 + φ 4 ^ 2 + φ 5 ^ 2 + φ 6 ^ 2)
    | 4 => 16 * (φ 0 * φ 6 + φ 1 * φ 5 + φ 2 * φ 4)
    | _ => 4 * ((φ 0 + φ 6) * (φ 1 + φ 5) + (φ 0 + φ 6) * (φ 2 + φ 4) + (φ 1 + φ 5) * (φ 2 + φ 4))
  have hinner : ∀ a b : Fin 7,
      ∑ i : Fin 7, ∑ j : Fin 7,
        (((Finset.univ : Finset (Fin 48)).filter fun g => permS0 g a = i ∧ permS0 g b = j).card : ℝ) * (φ i * φ j) =
      clsSum (cls a.val b.val) := by
    intro a b
    simp_rw [ohS0_pair_class_count]
    change ∑ i : Fin 7, ∑ j : Fin 7,
      ((if cls a.val b.val = cls i.val j.val then
          match cls a.val b.val with | 0 => 48 | 1 => 8 | 2 => 8 | 3 => 8 | 4 => 8 | _ => 2
        else 0 : ℕ) : ℝ) * (φ i * φ j) = clsSum (cls a.val b.val)
    have hcls_lt : cls a.val b.val < 6 := by simp only [cls]; split_ifs <;> omega
    generalize cls a.val b.val = c at hcls_lt ⊢
    interval_cases c <;>
      (simp only [clsSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ, cls];
       norm_num; ring)
  rw [hexp]; simp_rw [hinner]
  unfold fiveInvQuad fiveInvOf
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ, cls, clsSum]
  norm_num; ring

lemma fiveInv_sum_of_equiv {α : Type*} (X : Finset α) (act : Fin 48 → α → α)
    (hmem : ∀ g x, x ∈ X → act g x ∈ X)
    (hinv_r : ∀ g x, act g (act (ohInv g) x) = x)
    (hinj : ∀ g, Function.Injective (act g))
    (n : α → Fin 7 → ℝ) (φ : Fin 7 → ℝ)
    (hsgn : ∀ g x, x ∈ X → ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ i : Fin 7, n (act g x) (permS0 g i) = s * n x i) :
    ∑ x ∈ X, (∑ i : Fin 7, n x i * φ i) ^ 2 =
    ∑ x ∈ X, fiveInvQuad (fiveInvOf (n x)) φ := by
  have h48 : (48 : ℝ) * ∑ x ∈ X, (∑ i : Fin 7, n x i * φ i) ^ 2 =
      48 * ∑ x ∈ X, fiveInvQuad (fiveInvOf (n x)) φ := by
    calc (48 : ℝ) * ∑ x ∈ X, (∑ i : Fin 7, n x i * φ i) ^ 2
        = ∑ g : Fin 48, ∑ x ∈ X, (∑ i : Fin 7, n x i * φ i) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
      _ = ∑ g : Fin 48, ∑ x ∈ X, (∑ i : Fin 7, n (act g x) i * φ i) ^ 2 := by
            apply Finset.sum_congr rfl; intro g _
            symm; apply Finset.sum_bij (fun x _ => act g x)
            · intro x hx; exact hmem g x hx
            · intro a _ b _ h; exact hinj g h
            · intro y hy; exact ⟨act (ohInv g) y, hmem (ohInv g) y hy, hinv_r g y⟩
            · intro _ _; rfl
      _ = ∑ x ∈ X, ∑ g : Fin 48, (∑ i : Fin 7, n (act g x) (permS0 g i) * φ (permS0 g i)) ^ 2 := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro g _
            congr 1; exact (Equiv.sum_comp (permS0Equiv g) (fun i => n (act g x) i * φ i)).symm
      _ = ∑ x ∈ X, ∑ g : Fin 48, (∑ i : Fin 7, n x i * φ (permS0 g i)) ^ 2 := by
            apply Finset.sum_congr rfl; intro x hx
            apply Finset.sum_congr rfl; intro g _
            obtain ⟨s, hs2, hs⟩ := hsgn g x hx
            simp_rw [hs, mul_assoc, ← Finset.mul_sum, mul_pow, hs2, one_mul]
      _ = ∑ x ∈ X, 48 * fiveInvQuad (fiveInvOf (n x)) φ := by
            apply Finset.sum_congr rfl; intro x _; exact fiveInv_avg_eq (n x) φ
      _ = _ := by rw [← Finset.mul_sum]
  linarith

-- 5. Generic Orbit Compression Lemma (`orbit_sum_eq`)
lemma orbit_sum_eq {α : Type*} [DecidableEq α] (X : Finset α)
    (act : Fin 48 → α → α)
    (hone : ∀ x, act 0 x = x)
    (hmul : ∀ g h x, act (ohMul g h) x = act g (act h x))
    (hmem : ∀ g x, x ∈ X → act g x ∈ X)
    (key : α → ℕ)
    (hkey : ∀ g x, key (act g x) = key x)
    (orbs : List (α × ℕ))
    (hrep_mem : ∀ e ∈ orbs, e.1 ∈ X)
    (hkeys_nd : (orbs.map (fun e => key e.1)).Nodup)
    (hstab : ∀ e ∈ orbs,
      e.2 * ((Finset.univ : Finset (Fin 48)).filter fun g => act g e.1 = e.1).card = 48)
    (hsum_sz : (orbs.map Prod.snd).sum = X.card)
    (f : α → ℝ)
    (hf : ∀ g x, x ∈ X → f (act g x) = f x) :
    ∑ x ∈ X, f x = (orbs.map fun e => (e.2 : ℝ) * f e.1).sum := by
  let orb (r : α) : Finset α := Finset.univ.image (fun g => act g r)
  have horb_sub : ∀ r ∈ X, orb r ⊆ X := by
    intro r hr y hy; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy; exact hmem g r hr
  have horb_card : ∀ e ∈ orbs, (orb e.1).card = e.2 := by
    intro e he
    set r := e.1; set st := ((Finset.univ : Finset (Fin 48)).filter fun g => act g r = r).card
    have hfib : ∀ y ∈ orb r, ((Finset.univ : Finset (Fin 48)).filter fun g => act g r = y).card = st := by
      intro y hy; obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp hy
      apply Finset.card_bij (fun g _ => ohMul (ohInv g0) g)
      · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rw [hmul, hg, ← hmul, ohMul_inv_left, hone]
      · intro g1 _ g2 _ h; exact (ohMulLeftEquiv (ohInv g0)).injective h
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        refine ⟨ohMul g0 h, by rw [hmul, hh], by rw [← ohMul_assoc, ohMul_inv_left, ohOne_mul]⟩
    have h48 : 48 = (orb r).card * st := by
      calc 48 = (Finset.univ : Finset (Fin 48)).card := by simp
        _ = ∑ y ∈ orb r, ((Finset.univ : Finset (Fin 48)).filter fun g => act g r = y).card := by
            rw [← Finset.card_eq_sum_card_image]
        _ = ∑ _y ∈ orb r, st := Finset.sum_congr rfl hfib
        _ = (orb r).card * st := by rw [Finset.sum_const, smul_eq_mul]
    have hst_eq := hstab e he
    have hst_pos : 0 < st := by
      apply Finset.card_pos.mpr; exact ⟨0, by simp [hone]⟩
    nlinarith
  have hkey_orb : ∀ r y, y ∈ orb r → key y = key r := by
    intro r y hy; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy; exact hkey g r
  have horb_sum : ∀ e ∈ orbs, ∑ y ∈ orb e.1, f y = (e.2 : ℝ) * f e.1 := by
    intro e he
    have : ∀ y ∈ orb e.1, f y = f e.1 := by
      intro y hy; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy; exact hf g e.1 (hrep_mem e he)
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, horb_card e he]
  have hdisj_union : ∀ (ls : List (α × ℕ)),
      (∀ e ∈ ls, e ∈ orbs) →
      (ls.map (fun e => key e.1)).Nodup →
      (ls.foldr (fun e acc => orb e.1 ∪ acc) ∅).card = (ls.map Prod.snd).sum ∧
      ∑ y ∈ ls.foldr (fun e acc => orb e.1 ∪ acc) ∅, f y = (ls.map fun e => (e.2 : ℝ) * f e.1).sum := by
    intro ls; induction ls with
    | nil => intro _ _; simp
    | cons e rest ih =>
      intro hsub hnd
      rw [List.map_cons, List.nodup_cons] at hnd
      have ih' := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hnd.2
      have hdisj : Disjoint (orb e.1) (rest.foldr (fun e acc => orb e.1 ∪ acc) ∅) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        have hky : key y = key e.1 := hkey_orb e.1 y hy1
        have hmem_rest : ∀ (rs : List (α × ℕ)),
            y ∈ rs.foldr (fun e acc => orb e.1 ∪ acc) ∅ → ∃ e' ∈ rs, key y = key e'.1 := by
          intro rs; induction rs with
          | nil => intro h; simp at h
          | cons a as iha =>
            intro h; simp only [List.foldr_cons, Finset.mem_union] at h
            rcases h with h1 | h2
            · exact ⟨a, List.mem_cons_self .., hkey_orb a.1 y h1⟩
            · obtain ⟨e', he', hk⟩ := iha h2; exact ⟨e', List.mem_cons_of_mem _ he', hk⟩
        obtain ⟨e', he', hke'⟩ := hmem_rest rest hy2
        exact hnd.1 (List.mem_map.mpr ⟨e', he', hke'.symm.trans hky⟩)
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact ⟨by rw [Finset.card_union_of_disjoint hdisj, horb_card e (hsub e (List.mem_cons_self ..)), ih'.1],
             by rw [Finset.sum_union hdisj, horb_sum e (hsub e (List.mem_cons_self ..)), ih'.2]⟩
  have hdu := hdisj_union orbs (fun _ h => h) hkeys_nd
  have hunion_sub : orbs.foldr (fun e acc => orb e.1 ∪ acc) ∅ ⊆ X := by
    have : ∀ (rs : List (α × ℕ)), (∀ e ∈ rs, e.1 ∈ X) →
        rs.foldr (fun e acc => orb e.1 ∪ acc) ∅ ⊆ X := by
      intro rs; induction rs with
      | nil => intro _; simp
      | cons a as iha =>
        intro hs; simp only [List.foldr_cons]
        exact Finset.union_subset (horb_sub a.1 (hs a (List.mem_cons_self ..)))
          (iha (fun x hx => hs x (List.mem_cons_of_mem _ hx)))
    exact this orbs hrep_mem
  have heqX : orbs.foldr (fun e acc => orb e.1 ∪ acc) ∅ = X :=
    Finset.eq_of_subset_of_card_le hunion_sub (by rw [hdu.1, hsum_sz])
  rw [← heqX, hdu.2]

-- 6. Equivariant function constructors (`evalEquiv` and `evalEquiv2`)
noncomputable def evalEquiv (tab : Finset Mode → ℝ) (S : Finset Mode) : ℝ :=
  (∑ g : Fin 48, chi g * permSign g S * tab (actS g S)) / 48

lemma evalEquiv_equivariant (tab : Finset Mode → ℝ) (h : Fin 48) (S : Finset Mode) :
    evalEquiv tab (actS h S) = chi h * permSign h S * evalEquiv tab S := by
  unfold evalEquiv
  have hrew : ∑ g : Fin 48, chi g * permSign g (actS h S) * tab (actS g (actS h S)) =
      chi h * permSign h S * ∑ g : Fin 48, chi g * permSign g S * tab (actS g S) := by
    have hcomp := Equiv.sum_comp (ohMulRightEquiv h) (fun g => chi g * permSign g S * tab (actS g S))
    rw [← hcomp, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _
    dsimp [ohMulRightEquiv]
    rw [chi_mul, permSign_mul, actS_mul]
    have hc := chi_sq h; have hp := permSign_sq h S
    calc chi g * permSign g (actS h S) * tab (actS g (actS h S))
        = (chi h ^ 2) * (permSign h S ^ 2) * (chi g * permSign g (actS h S) * tab (actS g (actS h S))) := by
            rw [hc, hp]; ring
      _ = _ := by ring
  rw [hrew]; ring

noncomputable def singleTab (r : Finset Mode) (sz : ℕ) (val : ℝ) (S : Finset Mode) : ℝ :=
  if S = r then (sz : ℝ) * val else 0

lemma evalEquiv_single_of_rep (r : Finset Mode) (sz : ℕ) (val : ℝ)
    (hstab : sz * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g r = r).card = 48)
    (hsign : val ≠ 0 → ∀ g : Fin 48, actS g r = r → chi g * permSign g r = 1)
    {S : Finset Mode} {g0 : Fin 48} (hg0 : actS g0 S = r) :
    evalEquiv (singleTab r sz val) S = chi g0 * permSign g0 S * val := by
  have heq := evalEquiv_equivariant (singleTab r sz val) g0 S
  rw [hg0] at heq
  have hval_r : evalEquiv (singleTab r sz val) r = val := by
    unfold evalEquiv singleTab
    by_cases hv : val = 0
    · subst hv; simp
    · have hterm : ∀ g : Fin 48,
          chi g * permSign g r * (if actS g r = r then (sz : ℝ) * val else 0) =
          if actS g r = r then (sz : ℝ) * val else 0 := fun g => by
        by_cases hg : actS g r = r
        · rw [ite_eq_left hg, hsign hv g hg, one_mul]
        · simp [hg]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      have h48 : (((Finset.univ : Finset (Fin 48)).filter fun g => actS g r = r).card : ℝ) * (sz : ℝ) = 48 := by
        have : ((Finset.univ : Finset (Fin 48)).filter fun g => actS g r = r).card * sz = 48 := by
          rw [mul_comm]; exact hstab
        exact_mod_cast this
      calc (((Finset.univ : Finset (Fin 48)).filter fun g => actS g r = r).card : ℝ) * ((sz : ℝ) * val) / 48
          = ((((Finset.univ : Finset (Fin 48)).filter fun g => actS g r = r).card : ℝ) * (sz : ℝ)) * val / 48 := by ring
        _ = 48 * val / 48 := by rw [h48]
        _ = val := by ring
  rw [hval_r] at heq
  have hc := chi_sq g0; have hp := permSign_sq g0 S
  calc evalEquiv (singleTab r sz val) S
      = (chi g0 ^ 2) * (permSign g0 S ^ 2) * evalEquiv (singleTab r sz val) S := by rw [hc, hp]; ring
    _ = chi g0 * permSign g0 S * (chi g0 * permSign g0 S * evalEquiv (singleTab r sz val) S) := by ring
    _ = chi g0 * permSign g0 S * val := by rw [← heq]

lemma evalEquiv_single_zero (r : Finset Mode) (sz : ℕ) (val : ℝ)
    {S : Finset Mode} (hnot : ∀ g : Fin 48, actS g S ≠ r) :
    evalEquiv (singleTab r sz val) S = 0 := by
  unfold evalEquiv singleTab
  have : ∑ g : Fin 48, chi g * permSign g S * (if actS g S = r then (sz : ℝ) * val else 0) = 0 :=
    Finset.sum_eq_zero fun g _ => by simp [hnot g]
  rw [this, zero_div]

noncomputable def evalEquiv2 (tab : Finset Mode × Finset Mode → ℝ) (p : Finset Mode × Finset Mode) : ℝ :=
  (∑ g : Fin 48, permSign g p.1 * permSign g p.2 * tab (actS g p.1, actS g p.2)) / 48

lemma evalEquiv2_equivariant (tab : Finset Mode × Finset Mode → ℝ) (h : Fin 48) (r0 r1 : Finset Mode) :
    evalEquiv2 tab (actS h r0, actS h r1) = permSign h r0 * permSign h r1 * evalEquiv2 tab (r0, r1) := by
  unfold evalEquiv2
  have hrew : ∑ g : Fin 48, permSign g (actS h r0) * permSign g (actS h r1) * tab (actS g (actS h r0), actS g (actS h r1)) =
      permSign h r0 * permSign h r1 * ∑ g : Fin 48, permSign g r0 * permSign g r1 * tab (actS g r0, actS g r1) := by
    have hcomp := Equiv.sum_comp (ohMulRightEquiv h) (fun g => permSign g r0 * permSign g r1 * tab (actS g r0, actS g r1))
    rw [← hcomp, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _
    dsimp [ohMulRightEquiv]
    rw [permSign_mul, permSign_mul, actS_mul, actS_mul]
    have p0 := permSign_sq h r0; have p1 := permSign_sq h r1
    calc permSign g (actS h r0) * permSign g (actS h r1) * tab (actS g (actS h r0), actS g (actS h r1))
        = (permSign h r0 ^ 2) * (permSign h r1 ^ 2) *
          (permSign g (actS h r0) * permSign g (actS h r1) * tab (actS g (actS h r0), actS g (actS h r1))) := by
            rw [p0, p1]; ring
      _ = _ := by ring
  rw [hrew]; ring

noncomputable def singleTab2 (r : Finset Mode × Finset Mode) (sz : ℕ) (val : ℝ) (p : Finset Mode × Finset Mode) : ℝ :=
  if p = r then (sz : ℝ) * val else 0

lemma evalEquiv2_single_of_rep (r0 r1 : Finset Mode) (sz : ℕ) (val : ℝ)
    (hstab : sz * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g r0 = r0 ∧ actS g r1 = r1).card = 48)
    (hsign : val ≠ 0 → ∀ g : Fin 48, actS g r0 = r0 → actS g r1 = r1 → permSign g r0 * permSign g r1 = 1)
    {p0 p1 : Finset Mode} {g0 : Fin 48} (h0 : actS g0 p0 = r0) (h1 : actS g0 p1 = r1) :
    evalEquiv2 (singleTab2 (r0, r1) sz val) (p0, p1) = permSign g0 p0 * permSign g0 p1 * val := by
  have heq := evalEquiv2_equivariant (singleTab2 (r0, r1) sz val) g0 p0 p1
  rw [h0, h1] at heq
  have hval_r : evalEquiv2 (singleTab2 (r0, r1) sz val) (r0, r1) = val := by
    unfold evalEquiv2 singleTab2
    by_cases hv : val = 0
    · subst hv; simp
    · have hterm : ∀ g : Fin 48,
          permSign g r0 * permSign g r1 * (if (actS g r0, actS g r1) = (r0, r1) then (sz : ℝ) * val else 0) =
          if actS g r0 = r0 ∧ actS g r1 = r1 then (sz : ℝ) * val else 0 := fun g => by
        by_cases hg : actS g r0 = r0 ∧ actS g r1 = r1
        · simp only [Prod.mk.injEq, hg, and_self, ite_true, hsign hv g hg.1 hg.2, one_mul]
        · simp only [Prod.mk.injEq, hg, ite_false, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      have h48 : (((Finset.univ : Finset (Fin 48)).filter fun g => actS g r0 = r0 ∧ actS g r1 = r1).card : ℝ) * (sz : ℝ) = 48 := by
        have : ((Finset.univ : Finset (Fin 48)).filter fun g => actS g r0 = r0 ∧ actS g r1 = r1).card * sz = 48 := by
          rw [mul_comm]; exact hstab
        exact_mod_cast this
      calc _ = ((((Finset.univ : Finset (Fin 48)).filter fun g => actS g r0 = r0 ∧ actS g r1 = r1).card : ℝ) * (sz : ℝ)) * val / 48 := by ring
        _ = 48 * val / 48 := by rw [h48]
        _ = val := by ring
  rw [hval_r] at heq
  have q0 := permSign_sq g0 p0; have q1 := permSign_sq g0 p1
  calc evalEquiv2 (singleTab2 (r0, r1) sz val) (p0, p1)
      = (permSign g0 p0 ^ 2) * (permSign g0 p1 ^ 2) * evalEquiv2 (singleTab2 (r0, r1) sz val) (p0, p1) := by rw [q0, q1]; ring
    _ = permSign g0 p0 * permSign g0 p1 * (permSign g0 p0 * permSign g0 p1 * evalEquiv2 (singleTab2 (r0, r1) sz val) (p0, p1)) := by ring
    _ = permSign g0 p0 * permSign g0 p1 * val := by rw [← heq]

lemma evalEquiv2_single_zero (r0 r1 : Finset Mode) (sz : ℕ) (val : ℝ)
    {p0 p1 : Finset Mode} (hnot : ∀ g : Fin 48, ¬(actS g p0 = r0 ∧ actS g p1 = r1)) :
    evalEquiv2 (singleTab2 (r0, r1) sz val) (p0, p1) = 0 := by
  unfold evalEquiv2 singleTab2
  have : ∑ g : Fin 48, permSign g p0 * permSign g p1 * (if (actS g p0, actS g p1) = (r0, r1) then (sz : ℝ) * val else 0) = 0 :=
    Finset.sum_eq_zero fun g _ => by simp only [Prod.mk.injEq, hnot g, ite_false, mul_zero]
  rw [this, zero_div]

end OhBridge


/-! ### Section 4C (Pre): `listLeBool`, `sortPairs_eq_of_perm`, `normSqM_ohNatM`, `dotM_ohNatM` -/

section Sector2Pre

def listLeBool : List ℕ → List ℕ → Bool
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys => match Nat.blt x y with | true => true | false => Nat.beq x y && listLeBool xs ys

lemma insertPairNat_perm (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    (FastM.insertPairNat x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold FastM.insertPairNat
    cases hb : Nat.blt x.1 y.1 || (Nat.beq x.1 y.1 && Nat.ble x.2 y.2)
    · dsimp only
      exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

def pairNatLe (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

lemma pairNatLe_trans : ∀ a b c : ℕ × ℕ, pairNatLe a b → pairNatLe b c → pairNatLe a c := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩) <;>
    simp [pairNatLe] at * <;> omega

lemma pairNatLe_antisymm : ∀ a b : ℕ × ℕ, pairNatLe a b → pairNatLe b a → a = b := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h1 h2; unfold pairNatLe at h1 h2
  exact Prod.ext (by omega) (by omega)

lemma sortPairs_eq_of_perm {xs ys : List (ℕ × ℕ)} (h : xs.Perm ys) :
    FastM.sortPairs xs = FastM.sortPairs ys := by
  have hperm : ∀ zs, (FastM.sortPairs zs).Perm zs := fun zs => by
    induction zs with
    | nil => exact List.Perm.refl _
    | cons a as ih => exact (insertPairNat_perm a _).trans (List.Perm.cons a ih)
  have hsort : ∀ zs, (FastM.sortPairs zs).Pairwise pairNatLe := fun zs => by
    induction zs with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      suffices ∀ x rs, rs.Pairwise pairNatLe → (FastM.insertPairNat x rs).Pairwise pairNatLe from this a _ ih
      intro x rs; induction rs with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons y ys ihy =>
        intro hp; rw [List.pairwise_cons] at hp
        unfold FastM.insertPairNat
        cases hb : Nat.blt x.1 y.1 || (Nat.beq x.1 y.1 && Nat.ble x.2 y.2)
        · dsimp only; rw [List.pairwise_cons]
          have hxy : ¬pairNatLe x y := by
            rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hb
            rintro (h1 | ⟨h1, h2⟩)
            · rw [Nat.blt_eq.mpr h1] at hb; cases hb.1
            · rcases hb.2 with h2' | h2'
              · rw [Nat.beq_eq.mpr h1] at h2'; cases h2'
              · rw [Nat.ble_eq.mpr h2] at h2'; cases h2'
          have hyx : pairNatLe y x := by unfold pairNatLe at hxy ⊢; omega
          refine ⟨fun z hz => ?_, ihy hp.2⟩
          rcases List.mem_cons.mp ((insertPairNat_perm x ys).mem_iff.mp hz) with rfl | hzy
          · exact hyx
          · exact hp.1 z hzy
        · dsimp only; rw [List.pairwise_cons]
          have hxy : pairNatLe x y := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at hb
            unfold pairNatLe; exact hb
          refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hp⟩
          rcases List.mem_cons.mp hz with rfl | hzy
          · exact hxy
          · exact pairNatLe_trans x y z hxy (hp.1 z hzy)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => pairNatLe_antisymm _ _)
    (hsort xs) (hsort ys) ((hperm xs).trans (h.trans (hperm ys).symm))

lemma normSqM_ohNatM (g : Fin 48) {k : ℕ} (hk : k < 27) :
    FastM.normSqM (FastM.ohNatM g.val k) = FastM.normSqM k := by
  have h1 := ohAct_normSq g (modeOfNat k)
  rw [ohAct_modeOfNat g hk] at h1
  have hm := fun x => mom_modeOfNat x
  have hns : ∀ x, (FastM.normSqM x : ℤ) = normSq (modeOfNat x) := fun x => by
    unfold FastM.normSqM; rw [normSq_expand, (hm x).1, (hm x).2.1, (hm x).2.2]
    have : 0 ≤ momentum (modeOfNat x) 0 * momentum (modeOfNat x) 0 +
        momentum (modeOfNat x) 1 * momentum (modeOfNat x) 1 +
        momentum (modeOfNat x) 2 * momentum (modeOfNat x) 2 := by nlinarith
    rw [Int.toNat_of_nonneg this]; ring
  have := hns (FastM.ohNatM g.val k)
  rw [h1, ← hns k] at this; exact_mod_cast this

lemma dotM_ohNatM (g : Fin 48) {a b : ℕ} (ha : a < 27) (hb : b < 27) :
    FastM.dotM (FastM.ohNatM g.val a) (FastM.ohNatM g.val b) = FastM.dotM a b := by
  have h1 := ohAct_dot g (modeOfNat a) (modeOfNat b)
  rw [ohAct_modeOfNat g ha, ohAct_modeOfNat g hb] at h1
  have hm := fun x => mom_modeOfNat x
  have hd : ∀ x y, (FastM.dotM x y : ℤ) = dotMode (modeOfNat x) (modeOfNat y) + 3 := fun x y => by
    unfold FastM.dotM dotMode; rw [(hm x).1, (hm x).2.1, (hm x).2.2, (hm y).1, (hm y).2.1, (hm y).2.2]
    have hx : ∀ ax, -1 ≤ momentum (modeOfNat x) ax ∧ momentum (modeOfNat x) ax ≤ 1 := fun ax => by
      unfold momentum; have := (modeOfNat x ax).isLt; omega
    have hy : ∀ ax, -1 ≤ momentum (modeOfNat y) ax ∧ momentum (modeOfNat y) ax ≤ 1 := fun ax => by
      unfold momentum; have := (modeOfNat y ax).isLt; omega
    have hnn : 0 ≤ momentum (modeOfNat x) 0 * momentum (modeOfNat y) 0 +
        momentum (modeOfNat x) 1 * momentum (modeOfNat y) 1 +
        momentum (modeOfNat x) 2 * momentum (modeOfNat y) 2 + 3 := by
      nlinarith [(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2, (hx 2).1, (hx 2).2,
                 (hy 0).1, (hy 0).2, (hy 1).1, (hy 1).2, (hy 2).1, (hy 2).2]
    rw [Int.toNat_of_nonneg hnn]
  have := hd (FastM.ohNatM g.val a) (FastM.ohNatM g.val b)
  rw [h1, ← hd a b] at this; exact_mod_cast this

end Sector2Pre


/-! ### Section 4C (Part 1): `mk*`, `kineticM`, `stateKey`/`pKey` invariance, `Tsector 2`/`sector 2 2`, `v2Fun`/`u0Fun`/`pFun`/`wFun`/`rhoTabFun` -/

section Sector2Defs

def mkR0 (p : ℕ) : Finset Mode := fermiSea.erase (modeOfNat p)
def mkS1 (p q : ℕ) : Finset Mode := insert (modeOfNat q) (fermiSea.erase (modeOfNat p))
def mkR1 (p1 p2 q : ℕ) : Finset Mode := insert (modeOfNat q) ((fermiSea.erase (modeOfNat p1)).erase (modeOfNat p2))
def mkT2 (p q1 q2 : ℕ) : Finset Mode := insert (modeOfNat q1) (insert (modeOfNat q2) (fermiSea.erase (modeOfNat p)))
def mkS2 (p1 p2 q1 q2 : ℕ) : Finset Mode := insert (modeOfNat q1) (insert (modeOfNat q2) ((fermiSea.erase (modeOfNat p1)).erase (modeOfNat p2)))

lemma s0NatsM_eq : FastM.s0NatsM = s0Nats := rfl
lemma outNatsM_eq : FastM.outNatsM = outNats := rfl
lemma s0Nats_nodup : s0Nats.Nodup := by decide
lemma s0Nats_lt_all : ∀ x ∈ s0Nats, x < 27 := by decide
lemma s0Nats_sorted : s0Nats.Pairwise (· < ·) := by decide
lemma outNats_lt_all : ∀ x ∈ outNats, x < 27 := by decide
lemma s0_out_disj : ∀ x ∈ s0Nats, x ∉ outNats := by decide

lemma modeOfNat_mem_fermiSea_iff {k : ℕ} (hk : k < 27) : modeOfNat k ∈ fermiSea ↔ k ∈ s0Nats := by
  rw [mem_fermiSea_iff_modeIndex, modeIndex_modeOfNat hk]

lemma modeOfNat_not_mem_fermiSea_iff {k : ℕ} (hk : k < 27) : modeOfNat k ∉ fermiSea ↔ k ∈ outNats := by
  rw [mem_fermiSea_iff_not_outNats, modeIndex_modeOfNat hk]

lemma list_erase_nodup_lt {x : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hlt : ∀ y ∈ xs, y < 27) :
    (FastM.eraseNat x xs).Nodup ∧ ∀ y ∈ FastM.eraseNat x xs, y < 27 := by
  rw [eraseNat_eq_erase]
  exact ⟨hnd.erase x, fun y hy => hlt y (List.mem_of_mem_erase hy)⟩

lemma list_erase_sorted {x : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· < ·)) :
    (FastM.eraseNat x xs).Pairwise (· < ·) := by
  rw [eraseNat_eq_erase]; exact hs.sublist (List.erase_sublist ..)

lemma insertNat_pairwise_lt {x : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· < ·)) (hx : x ∉ xs) :
    (FastM.insertNat x xs).Pairwise (· < ·) := by
  have hle := insertNat_sorted x (hs.imp le_of_lt)
  have hnd := insertNat_nodup (list_nodup_of_lt hs) hx
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have h1 := hle i j hi hj hij
  have hne : (FastM.insertNat x xs)[i] ≠ (FastM.insertNat x xs)[j] := fun he =>
    absurd ((List.Nodup.getElem_inj_iff hnd).mp he) (Nat.ne_of_lt hij)
  omega

lemma mkR0M_spec {p : ℕ} (hp : p ∈ s0Nats) :
    modeOfList (FastM.mkR0M p) = mkR0 p ∧
    (FastM.mkR0M p).Pairwise (· < ·) ∧ (∀ y ∈ FastM.mkR0M p, y < 27) := by
  refine ⟨?_, list_erase_sorted s0Nats_sorted, (list_erase_nodup_lt s0Nats_nodup s0Nats_lt_all).2⟩
  unfold FastM.mkR0M mkR0; rw [s0NatsM_eq, modeOfList_eraseNat_mem s0Nats_nodup hp s0Nats_lt_all, ← fermiSea_eq_ofList]

lemma mkS1M_spec {p q : ℕ} (hp : p ∈ s0Nats) (hq : q ∈ outNats) :
    modeOfList (FastM.mkS1M p q) = mkS1 p q ∧
    (FastM.mkS1M p q).Pairwise (· < ·) ∧ (∀ y ∈ FastM.mkS1M p q, y < 27) := by
  have h0 := mkR0M_spec hp
  have hqn : q ∉ FastM.mkR0M p := fun hm => by
    rw [FastM.mkR0M, s0NatsM_eq, eraseNat_eq_erase] at hm
    exact s0_out_disj q (List.mem_of_mem_erase hm) hq
  refine ⟨?_, insertNat_pairwise_lt h0.2.1 hqn, insertNat_lt (outNats_lt_all q hq) h0.2.2⟩
  change modeOfList (FastM.insertNat q (FastM.mkR0M p)) = insert (modeOfNat q) (mkR0 p)
  rw [modeOfList_insertNat, h0.1]

lemma mkR1M_spec {p1 p2 q : ℕ} (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hne : p1 ≠ p2) (hq : q ∈ outNats) :
    modeOfList (FastM.mkR1M p1 p2 q) = mkR1 p1 p2 q ∧
    (FastM.mkR1M p1 p2 q).Pairwise (· < ·) ∧ (∀ y ∈ FastM.mkR1M p1 p2 q, y < 27) := by
  have h0 := mkR0M_spec hp1
  have hp2m : p2 ∈ FastM.mkR0M p1 := by
    rw [FastM.mkR0M, s0NatsM_eq, eraseNat_eq_erase]; exact (List.mem_erase_of_ne hne.symm).mpr hp2
  have hnd0 := list_nodup_of_lt h0.2.1
  have hqn : q ∉ FastM.eraseNat p2 (FastM.mkR0M p1) := fun hm => by
    rw [eraseNat_eq_erase, FastM.mkR0M, s0NatsM_eq, eraseNat_eq_erase] at hm
    exact s0_out_disj q (List.mem_of_mem_erase (List.mem_of_mem_erase hm)) hq
  refine ⟨?_, insertNat_pairwise_lt (list_erase_sorted h0.2.1) hqn,
    insertNat_lt (outNats_lt_all q hq) (list_erase_nodup_lt hnd0 h0.2.2).2⟩
  change modeOfList (FastM.insertNat q (FastM.eraseNat p2 (FastM.mkR0M p1))) =
    insert (modeOfNat q) ((mkR0 p1).erase (modeOfNat p2))
  rw [modeOfList_insertNat, modeOfList_eraseNat_mem hnd0 hp2m h0.2.2, h0.1]

lemma mkT2M_spec {p q1 q2 : ℕ} (hp : p ∈ s0Nats) (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) (hne : q1 ≠ q2) :
    modeOfList (FastM.mkT2M p q1 q2) = mkT2 p q1 q2 ∧
    (FastM.mkT2M p q1 q2).Pairwise (· < ·) ∧ (∀ y ∈ FastM.mkT2M p q1 q2, y < 27) := by
  have h0 := mkR0M_spec hp
  have hq2n : q2 ∉ FastM.mkR0M p := fun hm => by
    rw [FastM.mkR0M, s0NatsM_eq, eraseNat_eq_erase] at hm
    exact s0_out_disj q2 (List.mem_of_mem_erase hm) hq2
  have hq1n : q1 ∉ FastM.insertNat q2 (FastM.mkR0M p) := fun hm => by
    rcases insertNat_mem.mp hm with rfl | hm2
    · exact hne rfl
    · rw [FastM.mkR0M, s0NatsM_eq, eraseNat_eq_erase] at hm2
      exact s0_out_disj q1 (List.mem_of_mem_erase hm2) hq1
  refine ⟨?_, insertNat_pairwise_lt (insertNat_pairwise_lt h0.2.1 hq2n) hq1n,
    insertNat_lt (outNats_lt_all q1 hq1) (insertNat_lt (outNats_lt_all q2 hq2) h0.2.2)⟩
  change modeOfList (FastM.insertNat q1 (FastM.insertNat q2 (FastM.mkR0M p))) =
    insert (modeOfNat q1) (insert (modeOfNat q2) (mkR0 p))
  rw [modeOfList_insertNat, modeOfList_insertNat, h0.1]

lemma mkS2M_spec {p1 p2 q1 q2 : ℕ} (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hpn : p1 ≠ p2)
    (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) (hqn : q1 ≠ q2) :
    modeOfList (FastM.mkS2M p1 p2 q1 q2) = mkS2 p1 p2 q1 q2 ∧
    (FastM.mkS2M p1 p2 q1 q2).Pairwise (· < ·) ∧ (∀ y ∈ FastM.mkS2M p1 p2 q1 q2, y < 27) := by
  have h1 := mkR1M_spec hp1 hp2 hpn hq2
  have hq1n : q1 ∉ FastM.mkR1M p1 p2 q2 := fun hm => by
    rcases insertNat_mem.mp hm with rfl | hm2
    · exact hqn rfl
    · rw [eraseNat_eq_erase, eraseNat_eq_erase, s0NatsM_eq] at hm2
      exact s0_out_disj q1 (List.mem_of_mem_erase (List.mem_of_mem_erase hm2)) hq1
  refine ⟨?_, insertNat_pairwise_lt h1.2.1 hq1n, insertNat_lt (outNats_lt_all q1 hq1) h1.2.2⟩
  change modeOfList (FastM.insertNat q1 (FastM.mkR1M p1 p2 q2)) = insert (modeOfNat q1) (mkR1 p1 p2 q2)
  rw [modeOfList_insertNat, h1.1]

lemma kineticEnergy_nonneg {S : Finset Mode} (hc : S.card = fermiSea.card) : 0 ≤ kineticEnergy S := by
  unfold kineticEnergy
  have hsub1 : (S \ fermiSea).card = (fermiSea \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S fermiSea
    have h2 := Finset.card_sdiff_add_card_inter fermiSea S
    rw [Finset.inter_comm] at h2; omega
  have hdiff : (∑ p ∈ S, normSq p) - (∑ p ∈ fermiSea, normSq p) =
      (∑ p ∈ S \ fermiSea, normSq p) - (∑ p ∈ fermiSea \ S, normSq p) := by
    have h1 : (∑ p ∈ S \ fermiSea, normSq p) + (∑ p ∈ S ∩ fermiSea, normSq p) = ∑ p ∈ S, normSq p := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S fermiSea), Finset.sdiff_union_inter]
    have h2 : (∑ p ∈ fermiSea \ S, normSq p) + (∑ p ∈ fermiSea ∩ S, normSq p) = ∑ p ∈ fermiSea, normSq p := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter fermiSea S), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at h2; linarith
  have hge : 2 * ((S \ fermiSea).card : ℤ) ≤ ∑ p ∈ S \ fermiSea, normSq p := by
    calc 2 * ((S \ fermiSea).card : ℤ) = ∑ _p ∈ S \ fermiSea, (2 : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
          have hn : p ∉ fermiSea := (Finset.mem_sdiff.mp hp).2
          simp only [fermiSea, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hn; omega
  have hle : ∑ p ∈ fermiSea \ S, normSq p ≤ ((fermiSea \ S).card : ℤ) := by
    calc _ ≤ ∑ _p ∈ fermiSea \ S, (1 : ℤ) := Finset.sum_le_sum fun p hp => by
          have hm : p ∈ fermiSea := (Finset.mem_sdiff.mp hp).1
          simp only [fermiSea, Finset.mem_filter, Finset.mem_univ, true_and] at hm; exact hm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsq : 0 ≤ ∑ ax : Fin 3, (∑ p ∈ S, momentum p ax) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma kineticM_modeOfList {xs : List ℕ} (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < 27)
    (hlen : xs.length = 7) :
    (FastM.kineticM xs : ℤ) = kineticEnergy (modeOfList xs) := by
  have hns : (xs.foldl (fun acc k => acc + FastM.normSqM k) 0 : ℤ) = ∑ p ∈ modeOfList xs, normSq p := by
    rw [sum_modeOfList _ hnd hlt]
    have hm : ∀ k, (FastM.normSqM k : ℤ) = normSq (modeOfNat k) := fun k => by
      have := mom_modeOfNat k; unfold FastM.normSqM; rw [normSq_expand, this.1, this.2.1, this.2.2]
      have hnn : 0 ≤ momentum (modeOfNat k) 0 * momentum (modeOfNat k) 0 +
          momentum (modeOfNat k) 1 * momentum (modeOfNat k) 1 +
          momentum (modeOfNat k) 2 * momentum (modeOfNat k) 2 := by nlinarith
      exact (Int.toNat_of_nonneg hnn).trans (by ring)
    have hf : ∀ (l : List ℕ) (a : ℤ),
        l.foldl (fun acc k => acc + (FastM.normSqM k : ℤ)) a = a + (l.map (fun k => normSq (modeOfNat k))).sum := fun l => by
      induction l with
      | nil => intro a; simp
      | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih, hm]; ring
    simpa using hf xs 0
  have hax : ∀ (ax : Fin 3) (mfn : ℕ → ℤ), (∀ k, mfn k = momentum (modeOfNat k) ax) →
      xs.foldl (fun acc k => acc + mfn k) 0 = ∑ p ∈ modeOfList xs, momentum p ax := fun ax mfn hm => by
    rw [sum_modeOfList _ hnd hlt]
    have hf : ∀ (l : List ℕ) (a : ℤ),
        l.foldl (fun acc k => acc + mfn k) a = a + (l.map (fun k => momentum (modeOfNat k) ax)).sum := fun l => by
      induction l with
      | nil => intro a; simp
      | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih, hm]; ring
    simpa using hf xs 0
  have hpx := hax 0 FastM.momX (fun k => (mom_modeOfNat k).1)
  have hpy := hax 1 FastM.momY (fun k => (mom_modeOfNat k).2.1)
  have hpz := hax 2 FastM.momZ (fun k => (mom_modeOfNat k).2.2)
  have hcard : (modeOfList xs).card = fermiSea.card := by
    rw [card_modeOfList hnd hlt, hlen, fermiSea_card]
  have hke_nn := kineticEnergy_nonneg hcard
  unfold FastM.kineticM kineticEnergy at hke_nn ⊢
  rw [Fin.sum_univ_three, fermiSea_normSq_sum, ← hns, ← hpx, ← hpy, ← hpz] at hke_nn ⊢
  have hcast : Int.ofNat (xs.foldl (fun acc k => acc + FastM.normSqM k) 0) =
      xs.foldl (fun acc k => acc + (FastM.normSqM k : ℤ)) 0 := by
    have hf : ∀ (l : List ℕ) (a : ℕ),
        ((l.foldl (fun acc k => acc + FastM.normSqM k) a : ℕ) : ℤ) =
        l.foldl (fun acc k => acc + (FastM.normSqM k : ℤ)) (a : ℤ) := fun l => by
      induction l with
      | nil => intro a; rfl
      | cons x xs ih => intro a; simp only [List.foldl_cons, ih, Nat.cast_add]
    exact hf xs 0
  have hnn : 0 ≤ xs.foldl (fun acc k => acc + (FastM.normSqM k : ℤ)) 0 - 6 +
      xs.foldl (fun acc k => acc + FastM.momX k) 0 * xs.foldl (fun acc k => acc + FastM.momX k) 0 +
      xs.foldl (fun acc k => acc + FastM.momY k) 0 * xs.foldl (fun acc k => acc + FastM.momY k) 0 +
      xs.foldl (fun acc k => acc + FastM.momZ k) 0 * xs.foldl (fun acc k => acc + FastM.momZ k) 0 := by
    simp_rw [← sq]; linarith [hke_nn]
  dsimp only
  rw [hcast, Int.toNat_of_nonneg hnn]; ring

-- `Oh`-invariant keys for lists of length `≤ 2` (covers ALL R0, S1, R1, T2, S2, P!)
lemma dotM_symm (a b : ℕ) : FastM.dotM a b = FastM.dotM b a := by
  unfold FastM.dotM; congr 1; ring

lemma pair_perm_cases {α : Type*} {a b : α} {ys : List α} (hp : [a, b].Perm ys) :
    ys = [a, b] ∨ ys = [b, a] := by
  have hlen := hp.length_eq
  cases ys with
  | nil => simp at hlen
  | cons c r1 =>
    cases r1 with
    | nil => simp at hlen
    | cons d r2 =>
      cases r2 with
      | cons _ _ => simp at hlen
      | nil =>
        have hc : c = a ∨ c = b := by simpa using hp.mem_iff.mpr (by simp)
        have hd : d = a ∨ d = b := by simpa using hp.mem_iff.mpr (by simp)
        rcases hc with hca | hcb
        · left; subst hca
          have := List.perm_singleton.mp hp.cons_inv.symm
          rw [this]
        · right
          have hsw : [c, a].Perm [a, c] := List.Perm.swap a c []
          have hp' : [c, a].Perm [c, d] := hsw.trans (hcb ▸ hp)
          have hda := List.perm_singleton.mp hp'.cons_inv.symm
          rw [hda, hcb]

lemma pairDots_le2_perm {xs ys : List ℕ} (hlen : xs.length ≤ 2) (hp : xs.Perm ys) :
    FastM.pairDots xs = FastM.pairDots ys := by
  cases xs with
  | nil => simp [List.perm_nil.mp hp.symm]
  | cons a rest =>
    cases rest with
    | nil => have := List.perm_singleton.mp hp.symm; subst this; rfl
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        rcases pair_perm_cases hp with rfl | rfl
        · rfl
        · simp [FastM.pairDots, FastM.pairDots.go, dotM_symm b a]
      | cons c rest3 => simp at hlen

lemma listLeBool_antisymm : ∀ {l1 l2 : List ℕ},
    listLeBool l1 l2 = true → listLeBool l2 l1 = true → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [listLeBool] at h
  | _ :: _, [], h, _ => by simp [listLeBool] at h
  | x :: xs, y :: ys, h1, h2 => by
    unfold listLeBool at h1 h2
    have hbeq_f : ∀ u v : ℕ, Nat.beq u v = false ↔ u ≠ v := fun u v => by
      constructor
      · intro hf he; rw [Nat.beq_eq.mpr he] at hf; cases hf
      · intro hne; cases hb : Nat.beq u v <;> [rfl; exact absurd (Nat.beq_eq.mp hb) hne]
    by_cases hxy : x < y
    · have hf1 : Nat.blt y x = false := by cases hb : Nat.blt y x <;> [rfl; exact absurd (Nat.blt_eq.mp hb) (by omega)]
      have hf2 : Nat.beq y x = false := (hbeq_f y x).mpr (by omega)
      rw [hf1, hf2] at h2; cases h2
    · by_cases hyx : y < x
      · have hf1 : Nat.blt x y = false := by cases hb : Nat.blt x y <;> [rfl; exact absurd (Nat.blt_eq.mp hb) (by omega)]
        have hf2 : Nat.beq x y = false := (hbeq_f x y).mpr (by omega)
        rw [hf1, hf2] at h1; cases h1
      · have he : x = y := by omega
        subst he
        have hf1 : Nat.blt x x = false := by cases hb : Nat.blt x x <;> [rfl; exact absurd (Nat.blt_eq.mp hb) (by omega)]
        have ht2 : Nat.beq x x = true := Nat.beq_eq.mpr rfl
        rw [hf1, ht2] at h1 h2
        exact congrArg₂ List.cons rfl (listLeBool_antisymm h1 h2)

lemma listLeBool_total : ∀ (l1 l2 : List ℕ),
    listLeBool l1 l2 = true ∨ listLeBool l2 l1 = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | x :: xs, y :: ys => by
    unfold listLeBool
    by_cases hxy : x < y
    · left; rw [Nat.blt_eq.mpr hxy]
    · by_cases hyx : y < x
      · right; rw [Nat.blt_eq.mpr hyx]
      · have he : x = y := by omega
        subst he
        have hf1 : Nat.blt x x = false := by cases hb : Nat.blt x x <;> [rfl; exact absurd (Nat.blt_eq.mp hb) (by omega)]
        have ht2 : Nat.beq x x = true := Nat.beq_eq.mpr rfl
        rw [hf1, ht2]; exact listLeBool_total xs ys

lemma insertNested_listLe_eq (l1 l2 : List ℕ) :
    FastM.insertNested.listLe l1 l2 = listLeBool l1 l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      unfold FastM.insertNested.listLe listLeBool
      by_cases h : x < y
      · rw [Nat.blt_eq.mpr h]
      · have hf : Nat.blt x y = false := by cases hb : Nat.blt x y <;> [rfl; exact absurd (Nat.blt_eq.mp hb) h]
        rw [hf]; by_cases he : x = y <;> simp [Nat.beq_eq, he, ih ys]

lemma sortNested_swap (a b : ℕ × List ℕ) :
    FastM.sortNested [a, b] = FastM.sortNested [b, a] := by
  rcases a with ⟨a1, l1⟩; rcases b with ⟨b1, l2⟩
  simp only [FastM.sortNested, FastM.insertNested, insertNested_listLe_eq]
  have hblt_f : ∀ u v : ℕ, ¬ u < v → Nat.blt u v = false := fun u v hn => by
    cases hb : Nat.blt u v <;> [rfl; exact absurd (Nat.blt_eq.mp hb) hn]
  have hbeq_f : ∀ u v : ℕ, u ≠ v → Nat.beq u v = false := fun u v hn => by
    cases hb : Nat.beq u v <;> [rfl; exact absurd (Nat.beq_eq.mp hb) hn]
  by_cases h1 : a1 < b1
  · simp only [Nat.blt_eq.mpr h1, hblt_f b1 a1 (by omega), hbeq_f b1 a1 (by omega), Bool.false_and]
  · by_cases h2 : b1 < a1
    · simp only [Nat.blt_eq.mpr h2, hblt_f a1 b1 (by omega), hbeq_f a1 b1 (by omega), Bool.false_and]
    · have he : a1 = b1 := by omega
      subst he
      simp only [hblt_f a1 a1 (by omega), Nat.beq_eq.mpr rfl, Bool.true_and]
      rcases listLeBool_total l1 l2 with hl1 | hl2
      · by_cases hl2' : listLeBool l2 l1 = true
        · have : l1 = l2 := listLeBool_antisymm hl1 hl2'; subst this; rfl
        · have hf : listLeBool l2 l1 = false := by cases h : listLeBool l2 l1 <;> simp_all
          simp [hl1, hf]
      · by_cases hl1' : listLeBool l1 l2 = true
        · have : l1 = l2 := listLeBool_antisymm hl1' hl2; subst this; rfl
        · have hf : listLeBool l1 l2 = false := by cases h : listLeBool l1 l2 <;> simp_all
          simp [hl2, hf]

lemma sortNested_perm_le2 {xs ys : List (ℕ × List ℕ)} (hlen : xs.length ≤ 2) (hp : xs.Perm ys) :
    FastM.sortNested xs = FastM.sortNested ys := by
  cases xs with
  | nil => simp [List.perm_nil.mp hp.symm]
  | cons a rest =>
    cases rest with
    | nil => have := List.perm_singleton.mp hp.symm; subst this; rfl
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        rcases pair_perm_cases hp with rfl | rfl
        · rfl
        · exact sortNested_swap a b
      | cons c rest3 => simp at hlen

lemma stateKeyM_perm_le2 {H1 H2 P1 P2 : List ℕ}
    (hHl : H1.length ≤ 2) (hPl : P1.length ≤ 2) (hH : H1.Perm H2) (hP : P1.Perm P2) :
    FastM.stateKeyM H1 P1 = FastM.stateKeyM H2 P2 := by
  unfold FastM.stateKeyM
  rw [insertSort_eq_of_perm (hH.map _), insertSort_eq_of_perm (hP.map _),
      pairDots_le2_perm hHl hH, pairDots_le2_perm hPl hP]
  have hc1 : FastM.sortNested (H1.map fun p => (FastM.normSqM p, FastM.insertSort (P1.map fun q => FastM.normSqM q * 7 + FastM.dotM p q))) =
      FastM.sortNested (H2.map fun p => (FastM.normSqM p, FastM.insertSort (P2.map fun q => FastM.normSqM q * 7 + FastM.dotM p q))) := by
    have hinner : ∀ p, FastM.insertSort (P1.map fun q => FastM.normSqM q * 7 + FastM.dotM p q) =
        FastM.insertSort (P2.map fun q => FastM.normSqM q * 7 + FastM.dotM p q) :=
      fun p => insertSort_eq_of_perm (hP.map _)
    simp_rw [hinner]
    exact sortNested_perm_le2 (by simpa using hHl) (hH.map _)
  have hc2 : FastM.sortNested (P1.map fun q => (FastM.normSqM q, FastM.insertSort (H1.map fun p => FastM.normSqM p * 7 + FastM.dotM p q))) =
      FastM.sortNested (P2.map fun q => (FastM.normSqM q, FastM.insertSort (H2.map fun p => FastM.normSqM p * 7 + FastM.dotM p q))) := by
    have hinner : ∀ q, FastM.insertSort (H1.map fun p => FastM.normSqM p * 7 + FastM.dotM p q) =
        FastM.insertSort (H2.map fun p => FastM.normSqM p * 7 + FastM.dotM p q) :=
      fun q => insertSort_eq_of_perm (hH.map _)
    simp_rw [hinner]
    exact sortNested_perm_le2 (by simpa using hPl) (hP.map _)
  rw [hc1, hc2]

lemma stateKeyM_ohNatM (g : Fin 48) {H P : List ℕ}
    (hHlt : ∀ x ∈ H, x < 27) (hPlt : ∀ x ∈ P, x < 27) :
    FastM.stateKeyM (H.map (FastM.ohNatM g.val)) (P.map (FastM.ohNatM g.val)) = FastM.stateKeyM H P := by
  have hns : ∀ xs : List ℕ, (∀ x ∈ xs, x < 27) → (xs.map (FastM.ohNatM g.val)).map FastM.normSqM = xs.map FastM.normSqM := by
    intro xs hlt; rw [List.map_map]; apply List.map_congr_left
    intro x hx; exact normSqM_ohNatM g (hlt x hx)
  have hpd : ∀ xs : List ℕ, (∀ x ∈ xs, x < 27) → FastM.pairDots (xs.map (FastM.ohNatM g.val)) = FastM.pairDots xs := by
    intro xs hlt; unfold FastM.pairDots; congr 1
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, FastM.pairDots.go, List.map_map]
      have ha : a < 27 := hlt a (List.mem_cons_self ..)
      have hr : ∀ x ∈ rest, x < 27 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have h1 : rest.map (FastM.dotM (FastM.ohNatM g.val a) ∘ FastM.ohNatM g.val) = rest.map (FastM.dotM a) :=
        List.map_congr_left fun x hx => dotM_ohNatM g ha (hr x hx)
      rw [h1, ih hr]
  have hc1 : (H.map (FastM.ohNatM g.val)).map (fun p =>
        (FastM.normSqM p, FastM.insertSort ((P.map (FastM.ohNatM g.val)).map (fun q => FastM.normSqM q * 7 + FastM.dotM p q)))) =
      H.map (fun p => (FastM.normSqM p, FastM.insertSort (P.map (fun q => FastM.normSqM q * 7 + FastM.dotM p q)))) := by
    rw [List.map_map]; apply List.map_congr_left; intro p hp
    have hplt := hHlt p hp
    refine Prod.ext (normSqM_ohNatM g hplt) ?_
    apply congrArg FastM.insertSort; simp only [List.map_map]; apply List.map_congr_left; intro q hq
    dsimp only [Function.comp]
    rw [normSqM_ohNatM g (hPlt q hq), dotM_ohNatM g hplt (hPlt q hq)]
  have hc2 : (P.map (FastM.ohNatM g.val)).map (fun q =>
        (FastM.normSqM q, FastM.insertSort ((H.map (FastM.ohNatM g.val)).map (fun p => FastM.normSqM p * 7 + FastM.dotM p q)))) =
      P.map (fun q => (FastM.normSqM q, FastM.insertSort (H.map (fun p => FastM.normSqM p * 7 + FastM.dotM p q)))) := by
    rw [List.map_map]; apply List.map_congr_left; intro q hq
    have hqlt := hPlt q hq
    refine Prod.ext (normSqM_ohNatM g hqlt) ?_
    apply congrArg FastM.insertSort; simp only [List.map_map]; apply List.map_congr_left; intro p hp
    dsimp only [Function.comp]
    rw [normSqM_ohNatM g (hHlt p hp), dotM_ohNatM g (hHlt p hp) hqlt]
  unfold FastM.stateKeyM
  rw [hns H hHlt, hns P hPlt, hpd H hHlt, hpd P hPlt, hc1, hc2]

noncomputable def sortedIdx (X : Finset Mode) : List ℕ := FastM.insertSort ((X.image modeIndex).toList)

lemma sortedIdx_perm_image (X : Finset Mode) : (sortedIdx X).Perm ((X.image modeIndex).toList) :=
  insertSort_perm _

lemma sortedIdx_length (X : Finset Mode) : (sortedIdx X).length = X.card := by
  rw [(sortedIdx_perm_image X).length_eq, Finset.length_toList, Finset.card_image_of_injective _ modeIndex_injective]

lemma sortedIdx_lt (X : Finset Mode) : ∀ x ∈ sortedIdx X, x < 27 := fun x hx => by
  have hm := (sortedIdx_perm_image X).mem_iff.mp hx
  simp only [Finset.mem_toList, Finset.mem_image] at hm
  obtain ⟨p, _, rfl⟩ := hm; exact modeIndex_lt p

lemma sortedIdx_actS (g : Fin 48) (X : Finset Mode) :
    (sortedIdx (actS g X)).Perm ((sortedIdx X).map (FastM.ohNatM g.val)) := by
  have h1 := sortedIdx_perm_image (actS g X)
  have h2 := (sortedIdx_perm_image X).map (FastM.ohNatM g.val)
  have him : (actS g X).image modeIndex = (X.image modeIndex).image (FastM.ohNatM g.val) := by
    ext k; simp only [actS, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨modeIndex p, ⟨p, hp, rfl⟩, (modeIndex_ohAct g p).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨ohAct g p, ⟨p, hp, rfl⟩, modeIndex_ohAct g p⟩
  rw [him] at h1
  have hnd : ((X.image modeIndex).toList.map (FastM.ohNatM g.val)).Nodup := by
    refine (Finset.nodup_toList _).map_on ?_
    intro a ha b hb he
    simp only [Finset.mem_toList, Finset.mem_image] at ha hb
    obtain ⟨pa, _, rfl⟩ := ha; obtain ⟨pb, _, rfl⟩ := hb
    have := congrArg modeOfNat he
    rw [← ohAct_modeOfNat g (modeIndex_lt pa), ← ohAct_modeOfNat g (modeIndex_lt pb),
        modeOfNat_modeIndex, modeOfNat_modeIndex] at this
    exact congrArg modeIndex (ohAct_injective g this)
  have h3 : ((X.image modeIndex).image (FastM.ohNatM g.val)).toList.Perm
      ((X.image modeIndex).toList.map (FastM.ohNatM g.val)) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr
    intro k; simp only [Finset.mem_toList, Finset.mem_image, List.mem_map]
  exact h1.trans (h3.trans h2.symm)

noncomputable def stateKey (S : Finset Mode) : ℕ := FastM.stateKeyM (sortedIdx (fermiSea \ S)) (sortedIdx (S \ fermiSea))

lemma stateKey_ohInvariant (g : Fin 48) {S : Finset Mode}
    (hHl : (fermiSea \ S).card ≤ 2) (hPl : (S \ fermiSea).card ≤ 2) :
    stateKey (actS g S) = stateKey S := by
  unfold stateKey
  have hH : fermiSea \ actS g S = actS g (fermiSea \ S) := by rw [actS_sdiff, actS_fermiSea]
  have hP : actS g S \ fermiSea = actS g (S \ fermiSea) := by rw [actS_sdiff, actS_fermiSea]
  rw [hH, hP]
  have pH := sortedIdx_actS g (fermiSea \ S)
  have pP := sortedIdx_actS g (S \ fermiSea)
  have hHl' : (sortedIdx (actS g (fermiSea \ S))).length ≤ 2 := by
    rw [sortedIdx_length, actS_card]; exact hHl
  have hPl' : (sortedIdx (actS g (S \ fermiSea))).length ≤ 2 := by
    rw [sortedIdx_length, actS_card]; exact hPl
  rw [stateKeyM_perm_le2 hHl' hPl' pH pP, stateKeyM_ohNatM g (sortedIdx_lt _) (sortedIdx_lt _)]

noncomputable def pKey (p : Finset Mode × Finset Mode) : ℕ :=
  match sortedIdx (fermiSea \ p.1), sortedIdx (p.2 \ fermiSea) with
  | [p0], [q] => FastM.pKeyM p0 (sortedIdx (fermiSea \ p.2)) q
  | _, _ => 0

lemma pKey_ohInvariant (g : Fin 48) {r0 r1 : Finset Mode}
    (hr0 : r0 ∈ Rsector 0) (hr1 : r1 ∈ Rsector 1) :
    pKey (actS g r0, actS g r1) = pKey (r0, r1) := by
  have hc0 : (fermiSea \ r0).card = 1 := by
    simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hr0
    have h1 := Finset.card_sdiff_add_card_inter r0 fermiSea
    have h2 := Finset.card_sdiff_add_card_inter fermiSea r0
    rw [Finset.inter_comm] at h2; rw [hr0.1, hr0.2] at h1; rw [fermiSea_card] at h2; omega
  have hc1_p : (r1 \ fermiSea).card = 1 := by
    simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hr1; exact hr1.2
  have hc1_h : (fermiSea \ r1).card = 2 := by
    simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hr1
    have h1 := Finset.card_sdiff_add_card_inter r1 fermiSea
    have h2 := Finset.card_sdiff_add_card_inter fermiSea r1
    rw [Finset.inter_comm] at h2; rw [hr1.1, hr1.2] at h1; rw [fermiSea_card] at h2; omega
  obtain ⟨p0, hp0⟩ := List.length_eq_one_iff.mp (by rw [sortedIdx_length, hc0])
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp (by rw [sortedIdx_length, hc1_p])
  have hp0lt : p0 < 27 := sortedIdx_lt _ p0 (hp0 ▸ List.mem_singleton_self _)
  have hqlt : q < 27 := sortedIdx_lt _ q (hq ▸ List.mem_singleton_self _)
  have pH0 : sortedIdx (fermiSea \ actS g r0) = [FastM.ohNatM g.val p0] := by
    have := sortedIdx_actS g (fermiSea \ r0); rw [actS_sdiff, actS_fermiSea] at this
    rw [hp0, List.map_singleton] at this; exact List.perm_singleton.mp this
  have pP1 : sortedIdx (actS g r1 \ fermiSea) = [FastM.ohNatM g.val q] := by
    have := sortedIdx_actS g (r1 \ fermiSea); rw [actS_sdiff, actS_fermiSea] at this
    rw [hq, List.map_singleton] at this; exact List.perm_singleton.mp this
  have pH1 : (sortedIdx (fermiSea \ actS g r1)).Perm ((sortedIdx (fermiSea \ r1)).map (FastM.ohNatM g.val)) := by
    have : fermiSea \ actS g r1 = actS g (fermiSea \ r1) := by rw [actS_sdiff, actS_fermiSea]
    rw [this]; exact sortedIdx_actS g (fermiSea \ r1)
  unfold pKey; rw [pH0, pP1, hp0, hq]
  set H := sortedIdx (fermiSea \ r1)
  have hHlt : ∀ x ∈ H, x < 27 := sortedIdx_lt _
  have hHlen : H.length ≤ 2 := by rw [sortedIdx_length, hc1_h]
  have hmem_iff : FastM.listMem (FastM.ohNatM g.val p0) (sortedIdx (fermiSea \ actS g r1)) = FastM.listMem p0 H := by
    apply Bool.eq_iff_iff.mpr; simp only [listMem_iff, pH1.mem_iff, List.mem_map]
    constructor
    · rintro ⟨x, hx, he⟩
      have := congrArg modeOfNat he
      rw [← ohAct_modeOfNat g (hHlt x hx), ← ohAct_modeOfNat g hp0lt] at this
      have := modeOfNat_injOn (hHlt x hx) hp0lt (ohAct_injective g this)
      rwa [← this]
    · intro hp; exact ⟨p0, hp, rfl⟩
  have hns : ∀ xs : List ℕ, (∀ x ∈ xs, x < 27) → (xs.map (FastM.ohNatM g.val)).map FastM.normSqM = xs.map FastM.normSqM := by
    intro xs hlt; rw [List.map_map]; apply List.map_congr_left; intro x hx; exact normSqM_ohNatM g (hlt x hx)
  have hpd_aux : ∀ (xs : List ℕ), (∀ x ∈ xs, x < 27) →
      FastM.pairDots.go (xs.map (FastM.ohNatM g.val)) = FastM.pairDots.go xs := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hlt
      simp only [List.map_cons, FastM.pairDots.go, List.map_map]
      have ha : a < 27 := hlt a (List.mem_cons_self ..)
      have hr : ∀ x ∈ rest, x < 27 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have h1 : rest.map (FastM.dotM (FastM.ohNatM g.val a) ∘ FastM.ohNatM g.val) = rest.map (FastM.dotM a) :=
        List.map_congr_left fun x hx => dotM_ohNatM g ha (hr x hx)
      rw [h1, ih hr]
  unfold FastM.pKeyM; dsimp only
  rw [hmem_iff, normSqM_ohNatM g hp0lt, normSqM_ohNatM g hqlt, dotM_ohNatM g hp0lt hqlt,
      insertSort_eq_of_perm (pH1.map _), hns H hHlt,
      pairDots_le2_perm (by rw [pH1.length_eq, List.length_map]; exact hHlen) pH1,
      sortPairs_eq_of_perm (pH1.map _), sortPairs_eq_of_perm (pH1.map _)]
  have hcr : (H.map (FastM.ohNatM g.val)).map (fun p => (FastM.normSqM p, FastM.normSqM q * 7 + FastM.dotM p (FastM.ohNatM g.val q))) =
      H.map (fun p => (FastM.normSqM p, FastM.normSqM q * 7 + FastM.dotM p q)) := by
    rw [List.map_map]; apply List.map_congr_left; intro p hp; dsimp only [Function.comp]
    rw [normSqM_ohNatM g (hHlt p hp), dotM_ohNatM g (hHlt p hp) hqlt]
  have hp0h : (H.map (FastM.ohNatM g.val)).map (fun p => (FastM.normSqM p, FastM.dotM (FastM.ohNatM g.val p0) p)) =
      H.map (fun p => (FastM.normSqM p, FastM.dotM p0 p)) := by
    rw [List.map_map]; apply List.map_congr_left; intro p hp; dsimp only [Function.comp]
    rw [normSqM_ohNatM g (hHlt p hp), dotM_ohNatM g hp0lt (hHlt p hp)]
  rw [hcr, hp0h]; unfold FastM.pairDots; rw [hpd_aux H hHlt]

end Sector2Defs


/-! ### Section 4C (Mid): Orbit reps, `Pair7`/`Pair20`, `Rsector0_card`, `sum_Rsector1_eq`, `Rsector1_card` -/

section Sector2Mid

def r0Rep (i : Fin 2) : Finset Mode := mkR0 (FastM.r0GetM i.val)
def s1Rep (i : Fin 7) : Finset Mode := let (p, q) := FastM.s1GetM i.val; mkS1 p q
def r1Rep (i : Fin 16) : Finset Mode := let (p1, p2, q, _) := FastM.r1GetM i.val; mkR1 p1 p2 q
def t2Rep (i : Fin 44) : Finset Mode := let (p, q1, q2, _) := FastM.t2GetM i.val; mkT2 p q1 q2
def s2Rep (i : Fin 114) : Finset Mode := let (p1, p2, q1, q2) := FastM.s2GetM i.val; mkS2 p1 p2 q1 q2
def pRep (i : Fin 87) : Finset Mode × Finset Mode :=
  let (p0, p1, p2, q, _) := FastM.pGetM i.val; (mkR0 p0, mkR1 p1 p2 q)

def r0OrbsList : List (Finset Mode × ℕ) := (List.finRange 2).map fun i => (r0Rep i, FastM.r0SzM i.val)
def s1OrbsList : List (Finset Mode × ℕ) := (List.finRange 7).map fun i => (s1Rep i, FastM.s1SzM i.val)
def r1OrbsList : List (Finset Mode × ℕ) := (List.finRange 16).map fun i => (r1Rep i, FastM.r1SzM i.val)
def t2OrbsList : List (Finset Mode × ℕ) := (List.finRange 44).map fun i => (t2Rep i, FastM.t2SzM i.val)
def s2OrbsList : List (Finset Mode × ℕ) := (List.finRange 114).map fun i => (s2Rep i, FastM.s2SzM i.val)
def pOrbsList : List ((Finset Mode × Finset Mode) × ℕ) := (List.finRange 87).map fun i => (pRep i, FastM.pSzM i.val)

abbrev Pair7 := { ab : Fin 7 × Fin 7 // ab.1 < ab.2 }
abbrev Pair20 := { ab : Fin 20 × Fin 20 // ab.1 < ab.2 }

lemma card_Pair7 : Fintype.card Pair7 = 21 := by decide
lemma card_Pair20 : Fintype.card Pair20 = 190 := by decide

lemma Rsector0_card : (Rsector 0).card = 7 := by
  have h : ∑ _R ∈ Rsector 0, (1 : ℝ) = ∑ _p : Fin 7, (1 : ℝ) := sum_Rsector0_eq (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_fin] at h
  exact_mod_cast h

lemma sum_Rsector1_eq (f : Finset Mode → ℝ) :
    ∑ R ∈ Rsector 1, f R = ∑ hp : Pair7, ∑ q : Fin 20,
      f (insert (outMode q) ((fermiSea.erase (s0Mode hp.val.1)).erase (s0Mode hp.val.2))) := by
  rw [← Fintype.sum_prod_type']; symm
  apply Finset.sum_bij (fun pq _ => insert (outMode pq.2) ((fermiSea.erase (s0Mode pq.1.val.1)).erase (s0Mode pq.1.val.2)))
  · intro ⟨⟨⟨p1, p2⟩, hlt⟩, q⟩ _
    simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : s0Mode p1 ≠ s0Mode p2 := fun h => absurd (s0Mode_inj h) (ne_of_lt hlt)
    have h1 : s0Mode p2 ∈ fermiSea.erase (s0Mode p1) := Finset.mem_erase.mpr ⟨hne.symm, s0Mode_mem p2⟩
    have h2 : outMode q ∉ (fermiSea.erase (s0Mode p1)).erase (s0Mode p2) :=
      fun hm => outMode_not_mem q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    have hsd : insert (outMode q) ((fermiSea.erase (s0Mode p1)).erase (s0Mode p2)) \ fermiSea = {outMode q} := by
      ext m; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨_, _, hm⟩, hnf⟩ <;> [rfl; exact absurd hm hnf]
      · rintro rfl; exact ⟨Or.inl rfl, outMode_not_mem q⟩
    refine ⟨?_, by rw [hsd, Finset.card_singleton]⟩
    rw [Finset.card_insert_of_notMem h2, Finset.card_erase_of_mem h1,
        Finset.card_erase_of_mem (s0Mode_mem p1), fermiSea_card]
  · intro ⟨⟨⟨p1, p2⟩, h1⟩, q1⟩ _ ⟨⟨⟨p3, p4⟩, h2⟩, q2⟩ _ heq
    have hq_eq : q1 = q2 := outMode_inj (Finset.singleton_injective (by
      have hsd : ∀ a b c, insert (outMode c) ((fermiSea.erase (s0Mode a)).erase (s0Mode b)) \ fermiSea = {outMode c} := by
        intro a b c; ext m; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨_, _, hm⟩, hnf⟩ <;> [rfl; exact absurd hm hnf]
        · rintro rfl; exact ⟨Or.inl rfl, outMode_not_mem c⟩
      have := congrArg (fun X => X \ fermiSea) heq; rwa [hsd, hsd] at this))
    have hp_set : ({s0Mode p1, s0Mode p2} : Finset Mode) = {s0Mode p3, s0Mode p4} := by
      have hsd : ∀ a b c, fermiSea \ insert (outMode c) ((fermiSea.erase (s0Mode a)).erase (s0Mode b)) = {s0Mode a, s0Mode b} := by
        intro a b c; ext m; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hmf, hns⟩; by_contra hno; push_neg at hno
          exact hns (Or.inr ⟨hno.2, hno.1, hmf⟩)
        · rintro (rfl | rfl)
          · exact ⟨s0Mode_mem a, fun h => by rcases h with h | ⟨_, hn, _⟩ <;> [exact outMode_not_mem c (h ▸ s0Mode_mem a); exact hn rfl]⟩
          · exact ⟨s0Mode_mem b, fun h => by rcases h with h | ⟨hn, _, _⟩ <;> [exact outMode_not_mem c (h ▸ s0Mode_mem b); exact hn rfl]⟩
      have := congrArg (fun X => fermiSea \ X) heq; rwa [hsd, hsd] at this
    have hm1 : s0Mode p1 ∈ ({s0Mode p3, s0Mode p4} : Finset Mode) := hp_set ▸ by simp
    have hm2 : s0Mode p2 ∈ ({s0Mode p3, s0Mode p4} : Finset Mode) := hp_set ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have e1 := hm1.imp (fun h => s0Mode_inj h) (fun h => s0Mode_inj h)
    have e2 := hm2.imp (fun h => s0Mode_inj h) (fun h => s0Mode_inj h)
    have hp_eq : (p1, p2) = (p3, p4) := by
      rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;>
        first | rfl | exact absurd h1 (lt_irrefl _) | exact absurd h2 (lt_irrefl _) | exact absurd (h1.trans h2) (lt_irrefl _)
    exact Prod.ext (Subtype.ext hp_eq) hq_eq
  · intro R hR
    simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    obtain ⟨qm, hqm⟩ := Finset.card_eq_one.mp hR.2
    obtain ⟨qi, hqi⟩ := exists_outMode (Finset.mem_sdiff.mp (hqm ▸ Finset.mem_singleton_self qm)).2
    have hc2 : (fermiSea \ R).card = 2 := by
      have h1 := Finset.card_sdiff_add_card_inter R fermiSea
      have h2 := Finset.card_sdiff_add_card_inter fermiSea R
      rw [Finset.inter_comm] at h2; rw [hR.1, hR.2] at h1; rw [fermiSea_card] at h2; omega
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨ai, hai⟩ := exists_s0Mode (Finset.mem_sdiff.mp (hpair ▸ by simp : a ∈ fermiSea \ R)).1
    obtain ⟨bi, hbi⟩ := exists_s0Mode (Finset.mem_sdiff.mp (hpair ▸ by simp : b ∈ fermiSea \ R)).1
    have hne : ai ≠ bi := fun h => hab (by rw [← hai, ← hbi, h])
    let p1 := min ai bi; let p2 := max ai bi
    have hlt : p1 < p2 := by simp [p1, p2]; omega
    have hpair' : fermiSea \ R = {s0Mode p1, s0Mode p2} := by
      rw [hpair, ← hai, ← hbi]
      rcases lt_or_gt_of_ne hne with h | h
      · simp [p1, p2, min_eq_left h.le, max_eq_right h.le]
      · simp [p1, p2, min_eq_right h.le, max_eq_left h.le, Finset.pair_comm]
    refine ⟨(⟨(p1, p2), hlt⟩, qi), Finset.mem_univ _, ?_⟩
    rw [hqi]; ext m; simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hn2, hn1, hmf⟩)
      · exact (Finset.mem_sdiff.mp (hqm ▸ Finset.mem_singleton_self _)).1
      · by_contra hnr
        have : m ∈ fermiSea \ R := Finset.mem_sdiff.mpr ⟨hmf, hnr⟩
        rw [hpair'] at this; simp at this; tauto
    · intro hmr
      by_cases hmf : m ∈ fermiSea
      · right
        have hns : m ∉ fermiSea \ R := fun h => (Finset.mem_sdiff.mp h).2 hmr
        rw [hpair'] at hns; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hns
        exact ⟨hns.2, hns.1, hmf⟩
      · left; have : m ∈ R \ fermiSea := Finset.mem_sdiff.mpr ⟨hmr, hmf⟩
        rwa [hqm, Finset.mem_singleton] at this
  · intro _ _; rfl

lemma Rsector1_card : (Rsector 1).card = 420 := by
  have h : ∑ _R ∈ Rsector 1, (1 : ℝ) = ∑ _p : Pair7, ∑ _q : Fin 20, (1 : ℝ) := sum_Rsector1_eq (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, card_Pair7, Finset.card_fin, Fintype.card_fin] at h
  have : ((Rsector 1).card : ℝ) = (20 : ℝ) * 21 := by
    push_cast at h; linarith
  have h2 : ((Rsector 1).card : ℝ) = ((420 : ℕ) : ℝ) := by
    calc ((Rsector 1).card : ℝ) = 20 * 21 := this
      _ = ((420 : ℕ) : ℝ) := by norm_num
  exact_mod_cast h2

end Sector2Mid


/-! ### Section 4C (Part 2): `Tsector 2`, `sector 2 2`, `orbit_sum_eq` instantiations, `v2Fun`/`u0Fun`/`pFun`/`wFun`/`rhoTabFun`, `rayleigh_bounds_2`, `one_two_pair_energy_gap` -/

section Sector2Main

-- Helper: `Pair20` and `sum_Tsector2_eq`, `sum_sector2_eq`, `sum_trunc2_eq`
lemma sum_Tsector2_eq (f : Finset Mode → ℝ) :
    ∑ T ∈ Tsector 2, f T = ∑ p : Fin 7, ∑ hq : Pair20,
      f (insert (outMode hq.val.1) (insert (outMode hq.val.2) (fermiSea.erase (s0Mode p)))) := by
  rw [← Fintype.sum_prod_type']; symm
  have hsd : ∀ (p : Fin 7) (q1 q2 : Fin 20),
      insert (outMode q1) (insert (outMode q2) (fermiSea.erase (s0Mode p))) \ fermiSea = {outMode q1, outMode q2} := by
    intro p q1 q2; ext m; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | ⟨_, hm⟩, hnf⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hm hnf
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, outMode_not_mem q1⟩
      · exact ⟨Or.inr (Or.inl rfl), outMode_not_mem q2⟩
  have hsd' : ∀ (p : Fin 7) (q1 q2 : Fin 20),
      fermiSea \ insert (outMode q1) (insert (outMode q2) (fermiSea.erase (s0Mode p))) = {s0Mode p} := by
    intro p q1 q2; ext m; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hmf, hns⟩; by_contra hne; exact hns (Or.inr (Or.inr ⟨hne, hmf⟩))
    · rintro rfl; refine ⟨s0Mode_mem p, ?_⟩
      rintro (h | h | ⟨hn, _⟩)
      · exact outMode_not_mem q1 (h ▸ s0Mode_mem p)
      · exact outMode_not_mem q2 (h ▸ s0Mode_mem p)
      · exact hn rfl
  apply Finset.sum_bij (fun pq _ => insert (outMode pq.2.val.1) (insert (outMode pq.2.val.2) (fermiSea.erase (s0Mode pq.1))))
  · intro ⟨p, ⟨⟨q1, q2⟩, hlt⟩⟩ _
    simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and]
    have hqne : outMode q1 ≠ outMode q2 := fun h => absurd (outMode_inj h) (ne_of_lt hlt)
    have h2 : outMode q2 ∉ fermiSea.erase (s0Mode p) := fun hm => outMode_not_mem q2 (Finset.mem_of_mem_erase hm)
    have h1 : outMode q1 ∉ insert (outMode q2) (fermiSea.erase (s0Mode p)) := fun hm => by
      rcases Finset.mem_insert.mp hm with he | hm2
      · exact hqne he
      · exact outMode_not_mem q1 (Finset.mem_of_mem_erase hm2)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_erase_of_mem (s0Mode_mem p), fermiSea_card]
    · rw [hsd, Finset.card_pair hqne]
  · intro ⟨p1, ⟨⟨q1, q2⟩, h1⟩⟩ _ ⟨p2, ⟨⟨q3, q4⟩, h2⟩⟩ _ heq
    have hp_eq : p1 = p2 := s0Mode_inj (Finset.singleton_injective (by
      have := congrArg (fun X => fermiSea \ X) heq; rwa [hsd', hsd'] at this))
    have hq_set : ({outMode q1, outMode q2} : Finset Mode) = {outMode q3, outMode q4} := by
      have := congrArg (fun X => X \ fermiSea) heq; rwa [hsd, hsd] at this
    have hm1 : outMode q1 ∈ ({outMode q3, outMode q4} : Finset Mode) := hq_set ▸ by simp
    have hm2 : outMode q2 ∈ ({outMode q3, outMode q4} : Finset Mode) := hq_set ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have e1 := hm1.imp (fun h => outMode_inj h) (fun h => outMode_inj h)
    have e2 := hm2.imp (fun h => outMode_inj h) (fun h => outMode_inj h)
    have hq_eq : (q1, q2) = (q3, q4) := by
      rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;>
        first | rfl | exact absurd h1 (lt_irrefl _) | exact absurd h2 (lt_irrefl _) | exact absurd (h1.trans h2) (lt_irrefl _)
    exact Prod.ext hp_eq (Subtype.ext hq_eq)
  · intro T hT
    simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hc1 : (fermiSea \ T).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_inter T fermiSea
      have h2 := Finset.card_sdiff_add_card_inter fermiSea T
      rw [Finset.inter_comm] at h2; rw [hT.1, hT.2] at h1; rw [fermiSea_card] at h2; omega
    obtain ⟨pm, hpm⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨pi, hpi⟩ := exists_s0Mode (Finset.mem_sdiff.mp (hpm ▸ Finset.mem_singleton_self pm)).1
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hT.2
    obtain ⟨ai, hai⟩ := exists_outMode (Finset.mem_sdiff.mp (hpair ▸ by simp : a ∈ T \ fermiSea)).2
    obtain ⟨bi, hbi⟩ := exists_outMode (Finset.mem_sdiff.mp (hpair ▸ by simp : b ∈ T \ fermiSea)).2
    have hne : ai ≠ bi := fun h => hab (by rw [← hai, ← hbi, h])
    let q1 := min ai bi; let q2 := max ai bi
    have hlt : q1 < q2 := by simp [q1, q2]; omega
    have hpair' : T \ fermiSea = {outMode q1, outMode q2} := by
      rw [hpair, ← hai, ← hbi]
      rcases lt_or_gt_of_ne hne with h | h
      · simp [q1, q2, min_eq_left h.le, max_eq_right h.le]
      · simp [q1, q2, min_eq_right h.le, max_eq_left h.le, Finset.pair_comm]
    refine ⟨(pi, ⟨(q1, q2), hlt⟩), Finset.mem_univ _, ?_⟩
    rw [hpi]; ext m; simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (hm1 | hm2 | ⟨hne', hmf⟩)
      · have : m ∈ T \ fermiSea := by rw [hpair']; simp [hm1]
        exact (Finset.mem_sdiff.mp this).1
      · have : m ∈ T \ fermiSea := by rw [hpair']; simp [hm2]
        exact (Finset.mem_sdiff.mp this).1
      · by_contra hnt
        have : m ∈ fermiSea \ T := Finset.mem_sdiff.mpr ⟨hmf, hnt⟩
        rw [hpm, Finset.mem_singleton] at this; exact hne' this
    · intro hmt
      by_cases hmf : m ∈ fermiSea
      · right; right; refine ⟨fun h => ?_, hmf⟩
        subst h; exact (Finset.mem_sdiff.mp (hpm ▸ Finset.mem_singleton_self _)).2 hmt
      · have : m ∈ T \ fermiSea := Finset.mem_sdiff.mpr ⟨hmt, hmf⟩
        rw [hpair'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim Or.inl (Or.inr ∘ Or.inl)
  · intro _ _; rfl

lemma Tsector2_card : (Tsector 2).card = 1330 := by
  have h : ∑ _T ∈ Tsector 2, (1 : ℝ) = ∑ _p : Fin 7, ∑ _q : Pair20, (1 : ℝ) := sum_Tsector2_eq (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, card_Pair20, Finset.card_fin, Fintype.card_fin] at h
  have : ((Tsector 2).card : ℝ) = ((1330 : ℕ) : ℝ) := by
    push_cast at h ⊢; linarith
  exact_mod_cast this

lemma sum_sector2_eq (f : Finset Mode → ℝ) :
    ∑ S ∈ sector 2 2, f S.val = ∑ hp : Pair7, ∑ hq : Pair20,
      f (insert (outMode hq.val.1) (insert (outMode hq.val.2) ((fermiSea.erase (s0Mode hp.val.1)).erase (s0Mode hp.val.2)))) := by
  have hsd : ∀ (p1 p2 : Fin 7) (q1 q2 : Fin 20),
      insert (outMode q1) (insert (outMode q2) ((fermiSea.erase (s0Mode p1)).erase (s0Mode p2))) \ fermiSea = {outMode q1, outMode q2} := by
    intro p1 p2 q1 q2; ext m; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | ⟨_, _, hm⟩, hnf⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hm hnf
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, outMode_not_mem q1⟩
      · exact ⟨Or.inr (Or.inl rfl), outMode_not_mem q2⟩
  have hsd' : ∀ (p1 p2 : Fin 7) (q1 q2 : Fin 20),
      fermiSea \ insert (outMode q1) (insert (outMode q2) ((fermiSea.erase (s0Mode p1)).erase (s0Mode p2))) = {s0Mode p1, s0Mode p2} := by
    intro p1 p2 q1 q2; ext m; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hmf, hns⟩; by_contra hno; push_neg at hno
      exact hns (Or.inr (Or.inr ⟨hno.2, hno.1, hmf⟩))
    · rintro (rfl | rfl)
      · exact ⟨s0Mode_mem p1, by rintro (h | h | ⟨_, hn, _⟩) <;> first | exact outMode_not_mem q1 (h ▸ s0Mode_mem p1) | exact outMode_not_mem q2 (h ▸ s0Mode_mem p1) | exact hn rfl⟩
      · exact ⟨s0Mode_mem p2, by rintro (h | h | ⟨hn, _, _⟩) <;> first | exact outMode_not_mem q1 (h ▸ s0Mode_mem p2) | exact outMode_not_mem q2 (h ▸ s0Mode_mem p2) | exact hn rfl⟩
  rw [← Fintype.sum_prod_type']; symm
  let mk (pq : Pair7 × Pair20) : Finset Mode :=
    insert (outMode pq.2.val.1) (insert (outMode pq.2.val.2) ((fermiSea.erase (s0Mode pq.1.val.1)).erase (s0Mode pq.1.val.2)))
  have hcard_mk : ∀ pq, (mk pq).card = fermiSea.card := fun ⟨⟨⟨p1, p2⟩, hp⟩, ⟨⟨q1, q2⟩, hq⟩⟩ => by
    have hpne : s0Mode p1 ≠ s0Mode p2 := fun h => absurd (s0Mode_inj h) (ne_of_lt hp)
    have hqne : outMode q1 ≠ outMode q2 := fun h => absurd (outMode_inj h) (ne_of_lt hq)
    have hm2 : s0Mode p2 ∈ fermiSea.erase (s0Mode p1) := Finset.mem_erase.mpr ⟨hpne.symm, s0Mode_mem p2⟩
    have hn2 : outMode q2 ∉ (fermiSea.erase (s0Mode p1)).erase (s0Mode p2) :=
      fun hm => outMode_not_mem q2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    have hn1 : outMode q1 ∉ insert (outMode q2) ((fermiSea.erase (s0Mode p1)).erase (s0Mode p2)) := fun hm => by
      rcases Finset.mem_insert.mp hm with he | hm'
      · exact hqne he
      · exact outMode_not_mem q1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm'))
    simp only [mk]
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
        Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem (s0Mode_mem p1), fermiSea_card]
  have hsdc_mk : ∀ pq, (mk pq \ fermiSea).card = 2 := fun ⟨⟨⟨p1, p2⟩, _⟩, ⟨⟨q1, q2⟩, hq⟩⟩ => by
    have hqne : outMode q1 ≠ outMode q2 := fun h => absurd (outMode_inj h) (ne_of_lt hq)
    simp only [mk]; rw [hsd, Finset.card_pair hqne]
  apply Finset.sum_bij (fun pq _ => (⟨mk pq, hcard_mk pq, (hsdc_mk pq).le⟩ : Truncation 2))
  · intro pq _; unfold sector; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsdc_mk pq⟩
  · intro ⟨⟨⟨p1, p2⟩, hp1⟩, ⟨⟨q1, q2⟩, hq1⟩⟩ _ ⟨⟨⟨p3, p4⟩, hp2⟩, ⟨⟨q3, q4⟩, hq2⟩⟩ _ heq
    have hv := congrArg Subtype.val heq
    have hps : ({s0Mode p1, s0Mode p2} : Finset Mode) = {s0Mode p3, s0Mode p4} := by
      have := congrArg (fun X => fermiSea \ X) hv; simp only [mk] at this; rwa [hsd', hsd'] at this
    have hqs : ({outMode q1, outMode q2} : Finset Mode) = {outMode q3, outMode q4} := by
      have := congrArg (fun X => X \ fermiSea) hv; simp only [mk] at this; rwa [hsd, hsd] at this
    have hp1m : s0Mode p1 ∈ ({s0Mode p3, s0Mode p4} : Finset Mode) := hps ▸ by simp
    have hp2m : s0Mode p2 ∈ ({s0Mode p3, s0Mode p4} : Finset Mode) := hps ▸ by simp
    have hq1m : outMode q1 ∈ ({outMode q3, outMode q4} : Finset Mode) := hqs ▸ by simp
    have hq2m : outMode q2 ∈ ({outMode q3, outMode q4} : Finset Mode) := hqs ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1m hp2m hq1m hq2m
    have pe1 := hp1m.imp (fun h => s0Mode_inj h) (fun h => s0Mode_inj h)
    have pe2 := hp2m.imp (fun h => s0Mode_inj h) (fun h => s0Mode_inj h)
    have qe1 := hq1m.imp (fun h => outMode_inj h) (fun h => outMode_inj h)
    have qe2 := hq2m.imp (fun h => outMode_inj h) (fun h => outMode_inj h)
    have hpe : (p1, p2) = (p3, p4) := by
      rcases pe1 with rfl | rfl <;> rcases pe2 with rfl | rfl <;>
        first | rfl | exact absurd hp1 (lt_irrefl _) | exact absurd hp2 (lt_irrefl _) | exact absurd (hp1.trans hp2) (lt_irrefl _)
    have hqe : (q1, q2) = (q3, q4) := by
      rcases qe1 with rfl | rfl <;> rcases qe2 with rfl | rfl <;>
        first | rfl | exact absurd hq1 (lt_irrefl _) | exact absurd hq2 (lt_irrefl _) | exact absurd (hq1.trans hq2) (lt_irrefl _)
    exact Prod.ext (Subtype.ext hpe) (Subtype.ext hqe)
  · intro S hS
    have hS' : (S.val \ fermiSea).card = 2 := (Finset.mem_filter.mp hS).2
    have hc2 : (fermiSea \ S.val).card = 2 := by
      have h1 := Finset.card_sdiff_add_card_inter S.val fermiSea
      have h2 := Finset.card_sdiff_add_card_inter fermiSea S.val
      rw [Finset.inter_comm] at h2
      have hsc : S.val.card = fermiSea.card := S.property.1
      omega
    obtain ⟨pa, pb, hpab, hpair_p⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨qa, qb, hqab, hpair_q⟩ := Finset.card_eq_two.mp hS'
    obtain ⟨pai, hpai⟩ := exists_s0Mode (Finset.mem_sdiff.mp (hpair_p ▸ by simp : pa ∈ fermiSea \ S.val)).1
    obtain ⟨pbi, hpbi⟩ := exists_s0Mode (Finset.mem_sdiff.mp (hpair_p ▸ by simp : pb ∈ fermiSea \ S.val)).1
    obtain ⟨qai, hqai⟩ := exists_outMode (Finset.mem_sdiff.mp (hpair_q ▸ by simp : qa ∈ S.val \ fermiSea)).2
    obtain ⟨qbi, hqbi⟩ := exists_outMode (Finset.mem_sdiff.mp (hpair_q ▸ by simp : qb ∈ S.val \ fermiSea)).2
    have hpn : pai ≠ pbi := fun h => hpab (by rw [← hpai, ← hpbi, h])
    have hqn : qai ≠ qbi := fun h => hqab (by rw [← hqai, ← hqbi, h])
    let p1 := min pai pbi; let p2 := max pai pbi
    let q1 := min qai qbi; let q2 := max qai qbi
    have hplt : p1 < p2 := by simp [p1, p2]; omega
    have hqlt : q1 < q2 := by simp [q1, q2]; omega
    have hpp' : fermiSea \ S.val = {s0Mode p1, s0Mode p2} := by
      rw [hpair_p, ← hpai, ← hpbi]
      rcases lt_or_gt_of_ne hpn with h | h
      · simp [p1, p2, min_eq_left h.le, max_eq_right h.le]
      · simp [p1, p2, min_eq_right h.le, max_eq_left h.le, Finset.pair_comm]
    have hqp' : S.val \ fermiSea = {outMode q1, outMode q2} := by
      rw [hpair_q, ← hqai, ← hqbi]
      rcases lt_or_gt_of_ne hqn with h | h
      · simp [q1, q2, min_eq_left h.le, max_eq_right h.le]
      · simp [q1, q2, min_eq_right h.le, max_eq_left h.le, Finset.pair_comm]
    refine ⟨(⟨(p1, p2), hplt⟩, ⟨(q1, q2), hqlt⟩), Finset.mem_univ _, Subtype.ext ?_⟩
    ext m; simp only [mk, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (hm1 | hm2 | ⟨hn2, hn1, hmf⟩)
      · have : m ∈ S.val \ fermiSea := by rw [hqp']; simp [hm1]
        exact (Finset.mem_sdiff.mp this).1
      · have : m ∈ S.val \ fermiSea := by rw [hqp']; simp [hm2]
        exact (Finset.mem_sdiff.mp this).1
      · by_contra hns
        have : m ∈ fermiSea \ S.val := Finset.mem_sdiff.mpr ⟨hmf, hns⟩
        rw [hpp'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hn1 rfl
        · exact hn2 rfl
    · intro hms
      by_cases hmf : m ∈ fermiSea
      · right; right
        have hn : m ∉ fermiSea \ S.val := fun h => (Finset.mem_sdiff.mp h).2 hms
        rw [hpp'] at hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        exact ⟨hn.2, hn.1, hmf⟩
      · have : m ∈ S.val \ fermiSea := Finset.mem_sdiff.mpr ⟨hms, hmf⟩
        rw [hqp'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim Or.inl (Or.inr ∘ Or.inl)
  · intro _ _; rfl

def S1set : Finset (Finset Mode) := Finset.univ.filter fun S => S.card = 7 ∧ (S \ fermiSea).card = 1
def S2set : Finset (Finset Mode) := Finset.univ.filter fun S => S.card = 7 ∧ (S \ fermiSea).card = 2

lemma sum_sector_eq_set (n k : ℕ) (hk : k ≤ n) (f : Finset Mode → ℝ) :
    ∑ S ∈ sector n k, f S.val =
    ∑ S ∈ Finset.univ.filter (fun S : Finset Mode => S.card = 7 ∧ (S \ fermiSea).card = k), f S := by
  apply Finset.sum_bij (fun S _ => S.val)
  · intro S hS; simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨S.property.1.trans fermiSea_card, hS⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine ⟨⟨S, hS.1.trans fermiSea_card.symm, by omega⟩, ?_, rfl⟩
    unfold sector; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩
  · intro _ _; rfl

lemma S1set_card : S1set.card = 140 := by
  have h : ∑ _S ∈ S1set, (1 : ℝ) = ∑ _S ∈ sector 1 1, (1 : ℝ) := (sum_sector_eq_set 1 1 le_rfl (fun _ => 1)).symm
  rw [sum_sector1_eq le_rfl] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_fin] at h
  have : (S1set.card : ℝ) = ((140 : ℕ) : ℝ) := by
    push_cast at h ⊢; linarith
  exact_mod_cast this

lemma S2set_card : S2set.card = 3990 := by
  have h : ∑ _S ∈ S2set, (1 : ℝ) = ∑ _S ∈ sector 2 2, (1 : ℝ) := (sum_sector_eq_set 2 2 le_rfl (fun _ => 1)).symm
  rw [sum_sector2_eq (fun _ => 1)] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, card_Pair7, card_Pair20] at h
  have : (S2set.card : ℝ) = ((3990 : ℕ) : ℝ) := by
    push_cast at h ⊢; linarith
  exact_mod_cast this

lemma sum_trunc2_eq (f : Truncation 2 → ℝ) :
    ∑ S : Truncation 2, f S = f (mkS0T 2) + (∑ S ∈ sector 2 1, f S) + (∑ S ∈ sector 2 2, f S) := by
  classical
  have hd01 : mkS0T 2 ∉ sector 2 1 := by
    intro h; simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [show (mkS0T 2).val = fermiSea from rfl, Finset.sdiff_self, Finset.card_empty] at h; omega
  have hd02 : mkS0T 2 ∉ sector 2 2 := by
    intro h; simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [show (mkS0T 2).val = fermiSea from rfl, Finset.sdiff_self, Finset.card_empty] at h; omega
  have hd12 : Disjoint (sector 2 1) (sector 2 2) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hsp : (Finset.univ : Finset (Truncation 2)) = insert (mkS0T 2) (sector 2 1 ∪ sector 2 2) := by
    ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, sector, Finset.mem_filter, true_and, true_iff]
    have hle := S.property.2
    by_cases h0 : (S.val \ fermiSea).card = 0
    · left; apply Subtype.ext
      exact Finset.eq_of_subset_of_card_le
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
        (by change fermiSea.card ≤ S.val.card; rw [S.property.1])
    · right; omega
  rw [hsp, Finset.sum_insert (Finset.notMem_union.mpr ⟨hd01, hd02⟩), Finset.sum_union hd12, add_assoc]

-- `actS` preserves all 5 sets (`Rsector 0`, `Rsector 1`, `Tsector 2`, `S1set`, `S2set`)
lemma actS_mem_Rsector {k : ℕ} (g : Fin 48) {R : Finset Mode} (hR : R ∈ Rsector k) :
    actS g R ∈ Rsector k := by
  simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
  rw [actS_card, ← actS_fermiSea g, ← actS_sdiff, actS_card]; exact hR

lemma actS_mem_Tsector {k : ℕ} (g : Fin 48) {T : Finset Mode} (hT : T ∈ Tsector k) :
    actS g T ∈ Tsector k := by
  simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
  rw [actS_card, ← actS_fermiSea g, ← actS_sdiff, actS_card]; exact hT

lemma actS_mem_S1set (g : Fin 48) {S : Finset Mode} (hS : S ∈ S1set) : actS g S ∈ S1set := by
  simp only [S1set, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  rw [actS_card, ← actS_fermiSea g, ← actS_sdiff, actS_card]; exact hS

lemma actS_mem_S2set (g : Fin 48) {S : Finset Mode} (hS : S ∈ S2set) : actS g S ∈ S2set := by
  simp only [S2set, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  rw [actS_card, ← actS_fermiSea g, ← actS_sdiff, actS_card]; exact hS

-- Orbit-stabilizer count helper: `actS g S = S` via `(H, P)` lists
lemma modeOfList_inj_sorted {l1 l2 : List ℕ}
    (hs1 : l1.Pairwise (· < ·)) (hs2 : l2.Pairwise (· < ·))
    (h1 : ∀ x ∈ l1, x < 27) (h2 : ∀ x ∈ l2, x < 27)
    (he : modeOfList l1 = modeOfList l2) : l1 = l2 := by
  have hmem : ∀ x, x ∈ l1 ↔ x ∈ l2 := fun x => by
    constructor
    · intro hx
      have : modeOfNat x ∈ modeOfList l2 := by
        rw [← he]; simp only [modeOfList, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩
      simp only [modeOfList, List.mem_toFinset, List.mem_map] at this
      obtain ⟨y, hy, hyx⟩ := this
      have := modeOfNat_injOn (h2 y hy) (h1 x hx) hyx; exact this ▸ hy
    · intro hx
      have : modeOfNat x ∈ modeOfList l1 := by
        rw [he]; simp only [modeOfList, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩
      simp only [modeOfList, List.mem_toFinset, List.mem_map] at this
      obtain ⟨y, hy, hyx⟩ := this
      have := modeOfNat_injOn (h1 y hy) (h2 x hx) hyx; exact this ▸ hy
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (hs1.imp le_of_lt) (hs2.imp le_of_lt)
    ((List.perm_ext_iff_of_nodup (list_nodup_of_lt hs1) (list_nodup_of_lt hs2)).mpr hmem)

lemma actS_modeOfList_eq_iff (g : Fin 48) {lA lB : List ℕ}
    (hsA : lA.Pairwise (· < ·)) (hsB : lB.Pairwise (· < ·))
    (hA : ∀ x ∈ lA, x < 27) (hB : ∀ x ∈ lB, x < 27) :
    actS g (modeOfList lA) = modeOfList lB ↔ FastM.insertSort (lA.map (FastM.ohNatM g.val)) = lB := by
  have him : actS g (modeOfList lA) = modeOfList (lA.map (FastM.ohNatM g.val)) := by
    ext m; simp only [actS, modeOfList, Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨FastM.ohNatM g.val x, ⟨x, hx, rfl⟩, (ohAct_modeOfNat g (hA x hx)).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨modeOfNat x, ⟨x, hx, rfl⟩, ohAct_modeOfNat g (hA x hx)⟩
  have hnd_m : (lA.map (FastM.ohNatM g.val)).Nodup :=
    (list_nodup_of_lt hsA).map_on fun a ha b hb he => by
      have := congrArg modeOfNat he
      rw [← ohAct_modeOfNat g (hA a ha), ← ohAct_modeOfNat g (hA b hb)] at this
      exact modeOfNat_injOn (hA a ha) (hA b hb) (ohAct_injective g this)
  have hpm : (FastM.insertSort (lA.map (FastM.ohNatM g.val))).Perm (lA.map (FastM.ohNatM g.val)) := insertSort_perm _
  have hlt_m : ∀ y ∈ FastM.insertSort (lA.map (FastM.ohNatM g.val)), y < 27 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hpm.mem_iff.mp hy)
    exact ohNatM_lt g (hA x hx)
  have hs_m : (FastM.insertSort (lA.map (FastM.ohNatM g.val))).Pairwise (· < ·) := by
    have hle := insertSort_sorted (lA.map (FastM.ohNatM g.val))
    have hnd := hpm.nodup_iff.mpr hnd_m
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have := hle i j hi hj hij
    have hne : (FastM.insertSort (lA.map (FastM.ohNatM g.val)))[i] ≠ (FastM.insertSort (lA.map (FastM.ohNatM g.val)))[j] :=
      fun he => absurd ((List.Nodup.getElem_inj_iff hnd).mp he) (Nat.ne_of_lt hij)
    omega
  have heq_m : modeOfList (lA.map (FastM.ohNatM g.val)) = modeOfList (FastM.insertSort (lA.map (FastM.ohNatM g.val))) := by
    ext m; simp only [modeOfList, List.mem_toFinset, List.mem_map, ← hpm.mem_iff]
  rw [him, heq_m]
  constructor
  · exact modeOfList_inj_sorted hs_m hsB hlt_m hB
  · intro h; rw [h]

lemma actS_eq_iff_HP (g : Fin 48) (S1 S2 : Finset Mode) :
    actS g S1 = S2 ↔ actS g (fermiSea \ S1) = fermiSea \ S2 ∧ actS g (S1 \ fermiSea) = S2 \ fermiSea := by
  constructor
  · rintro rfl; exact ⟨by rw [actS_sdiff, actS_fermiSea], by rw [actS_sdiff, actS_fermiSea]⟩
  · rintro ⟨hH, hP⟩
    rw [actS_sdiff, actS_fermiSea] at hH hP
    ext m; by_cases hm : m ∈ fermiSea
    · have : m ∉ fermiSea \ actS g S1 ↔ m ∉ fermiSea \ S2 := by rw [hH]
      simp only [Finset.mem_sdiff, hm, true_and, not_not] at this; exact this
    · have : m ∈ actS g S1 \ fermiSea ↔ m ∈ S2 \ fermiSea := by rw [hP]
      simp only [Finset.mem_sdiff, hm, not_false_eq_true, and_true] at this; exact this

lemma sortedIdx_modeOfList_sorted {xs : List ℕ} (hs : xs.Pairwise (· < ·)) (hlt : ∀ x ∈ xs, x < 27) :
    sortedIdx (modeOfList xs) = xs := by
  unfold sortedIdx
  have hnd := list_nodup_of_lt hs
  have hpm : ((modeOfList xs).image modeIndex).toList.Perm xs := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr
    intro k; simp only [Finset.mem_toList, Finset.mem_image, modeOfList, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [modeIndex_modeOfNat (hlt x hx)]
    · intro hk; exact ⟨modeOfNat k, ⟨k, hk, rfl⟩, modeIndex_modeOfNat (hlt k hk)⟩
  rw [insertSort_eq_of_perm hpm, insertSort_eq_self (hs.imp le_of_lt)]

lemma foldl_count_eq_card {p : ℕ → Bool} :
    (FastM.rangeM 48).foldl (fun acc g => match p g with | true => acc + 1 | false => acc) 0 =
    ((Finset.univ : Finset (Fin 48)).filter fun g => p g.val = true).card := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a g => match p g with | true => a + 1 | false => a) acc =
      acc + (l.filter p).length := fun l => by
    induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.filter_cons]; cases p x <;> simp [ih] <;> omega
  rw [hgen, Nat.zero_add, ← List.toFinset_card_of_nodup ((rangeM_nodup 48).filter _)]
  symm; apply Finset.card_bij (fun g _ => g.val)
  · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [List.mem_toFinset, List.mem_filter, mem_rangeM]; exact ⟨g.isLt, hg⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro k hk; simp only [List.mem_toFinset, List.mem_filter, mem_rangeM] at hk
    exact ⟨⟨k, hk.1⟩, by simp [hk.2], rfl⟩

lemma sdiff_mk_HP (H P : Finset Mode) (hH : H ⊆ fermiSea) (hP : ∀ q ∈ P, q ∉ fermiSea) :
    let S := (fermiSea \ H) ∪ P
    fermiSea \ S = H ∧ S \ fermiSea = P := by
  intro S; constructor
  · ext m; simp only [S, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hmf, hn⟩; by_contra hnh; exact hn (Or.inl ⟨hmf, hnh⟩)
    · intro hmH; exact ⟨hH hmH, fun h => by rcases h with ⟨_, hn⟩ | hmp <;> [exact hn hmH; exact hP m hmp (hH hmH)]⟩
  · ext m; simp only [S, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨⟨hmf, _⟩ | hmP, hnf⟩ <;> [exact absurd hmf hnf; exact hmP]
    · intro hmP; exact ⟨Or.inr hmP, hP m hmP⟩

lemma mkR0_eq_union (p : ℕ) : mkR0 p = (fermiSea \ modeOfList [p]) ∪ modeOfList [] := by
  simp [mkR0, modeOfList, Finset.sdiff_singleton_eq_erase]
lemma mkS1_eq_union (p q : ℕ) : mkS1 p q = (fermiSea \ modeOfList [p]) ∪ modeOfList [q] := by
  simp [mkS1, modeOfList, Finset.sdiff_singleton_eq_erase]
lemma mkR1_eq_union (p1 p2 q : ℕ) : mkR1 p1 p2 q = (fermiSea \ modeOfList [p1, p2]) ∪ modeOfList [q] := by
  ext m; simp [mkR1, modeOfList]; tauto
lemma mkT2_eq_union (p q1 q2 : ℕ) : mkT2 p q1 q2 = (fermiSea \ modeOfList [p]) ∪ modeOfList [q1, q2] := by
  ext m; simp [mkT2, modeOfList]; tauto
lemma mkS2_eq_union (p1 p2 q1 q2 : ℕ) : mkS2 p1 p2 q1 q2 = (fermiSea \ modeOfList [p1, p2]) ∪ modeOfList [q1, q2] := by
  ext m; simp [mkS2, modeOfList]; tauto

lemma mk_HP_mem {H P : List ℕ} (hH : ∀ x ∈ H, x ∈ s0Nats) (hP : ∀ x ∈ P, x ∈ outNats) :
    (modeOfList H ⊆ fermiSea) ∧ (∀ q ∈ modeOfList P, q ∉ fermiSea) := by
  constructor
  · intro m hm; simp only [modeOfList, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨x, hx, rfl⟩ := hm; exact (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all x (hH x hx))).mpr (hH x hx)
  · intro m hm; simp only [modeOfList, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨x, hx, rfl⟩ := hm; exact (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all x (hP x hx))).mpr (hP x hx)

end Sector2Main


/-! ### Section 4C (Consts): Exact rational buckets and `Q_final` for `n = 2` -/

def pWitsAllData : List (List (ℕ × ℕ)) := [[(36, 4), (37, 12), (27, 28), (11, 0), (27, 24), (16, 8), (65, 0)], [(28, 4), (38, 36), (38, 44), (12, 0), (17, 24), (17, 8), (70, 0)], [(18, 4), (39, 14), (29, 28), (13, 0), (29, 24), (19, 8), (74, 0)], [(56, 4), (57, 12), (57, 28), (14, 0), (47, 24), (47, 8), (79, 0)], [(48, 4), (58, 37), (58, 45), (15, 0), (49, 24), (49, 8), (83, 0)], [(75, 4), (40, 12), (30, 28), (0, 0), (30, 24), (20, 8), (66, 0)], [(71, 4), (41, 36), (41, 44), (1, 0), (21, 24), (21, 8), (71, 0)], [(42, 4), (42, 12), (31, 28), (2, 0), (31, 24), (67, 8), (67, 0)], [(43, 20), (32, 12), (44, 28), (3, 0), (22, 24), (72, 8), (68, 0)], [(45, 6), (23, 12), (33, 28), (4, 0), (33, 24), (76, 8), (69, 0)], [(34, 4), (24, 12), (46, 46), (5, 0), (25, 24), (77, 32), (73, 0)], [(26, 6), (78, 14), (35, 28), (6, 0), (35, 24), (26, 8), (78, 0)], [(84, 4), (59, 12), (59, 28), (7, 0), (50, 24), (50, 8), (80, 0)], [(60, 4), (60, 12), (61, 28), (8, 0), (51, 24), (81, 8), (81, 0)], [(62, 21), (52, 12), (63, 29), (9, 0), (53, 24), (85, 8), (82, 0)], [(54, 22), (64, 14), (86, 45), (10, 0), (54, 24), (55, 9), (86, 0)]]
def pBktZ : ℤ × ℤ × ℤ × ℤ × ℤ := (7955760, (-9515592 : ℤ), 85001376, (-6602304 : ℤ), (-47338560 : ℤ))
def uBktZ : ℤ × ℤ × ℤ × ℤ × ℤ := (17390152176, 118191476736, 133880610816, 133880610816, 535522443264)
def rhoBktZ : ℤ × ℤ × ℤ × ℤ × ℤ := (22646421436620165528, (-19868167779162637248 : ℤ), 678797705093620412376, 32013771681829490760, (-692832076528425190992 : ℤ))
def s1BktZ (K : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ := match K with
  | 2 => (3007584, (-103421808 : ℤ), 4632022296, (-76653408 : ℤ), (-999002592 : ℤ))
  | 4 => (1670788080, (-403162560 : ℤ), 6519072528, (-178907880 : ℤ), (-1181119608 : ℤ))
  | 6 => (982146272, (-157018776 : ℤ), 2833674168, (-311989152 : ℤ), (-541336464 : ℤ))
  | 8 => (701784, (-39226032 : ℤ), 2686604832, (-139979376 : ℤ), (-354096720 : ℤ))
  | _ => (0, 0, 0, 0, 0)
def s2BktZ (K : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ := match K with
  | 2 => (61482264624, (-996882423936 : ℤ), 13308684393984, 5781516393984, (-2920942424064 : ℤ))
  | 4 => (664238466360, (-6006443663040 : ℤ), 157132669109760, 20659237109760, (-69329659560960 : ℤ))
  | 6 => (2463220647792, (-6820398242688 : ℤ), 129314368284672, 1323448284672, (-65891022861312 : ℤ))
  | 8 => (1194828448512, (-4740638832768 : ℤ), 128162698248192, 11008522248192, (-46774567007232 : ℤ))
  | 10 => (2311831187760, (-4533303296640 : ℤ), 33236923484160, (-1315252515840 : ℤ), (-9924546063360 : ℤ))
  | 12 => (1025764489200, (-1872856252800 : ℤ), 44404618099200, (-1403221900800 : ℤ), (-18997447603200 : ℤ))
  | 14 => (602623813752, (-852922360128 : ℤ), 19777054828032, (-812569171968 : ℤ), (-5517844687872 : ℤ))
  | 16 => (321511544064, (-467431716096 : ℤ), 2545934529024, (-81369470976 : ℤ), (-792373883904 : ℤ))
  | 18 => (579374545776, (-354585809664 : ℤ), 1424519356416, (-43368643584 : ℤ), 117693425664)
  | 20 => (649328832, (-17547061248 : ℤ), 1205270157312, (-31401842688 : ℤ), (-699687370752 : ℤ))
  | 22 => (0, 0, 97248000000, (-4320000000 : ℤ), (-92928000000 : ℤ))
  | _ => (0, 0, 0, 0, 0)
noncomputable def qA0 : ℝ := (41867805899696453794306413917718676490625397790161252483328771982260870332527 : ℝ) / 710135549831927669757303094831286887828216867507562200000000000000000000000000
noncomputable def qB0 : ℝ := (-4607597364580052848525059167033701890215278292177149570168341831600056435579 : ℝ) / 532601662373945752317977321123465165871162650630671650000000000000000000000000
noncomputable def qD1 : ℝ := (14741211665877559951170705769299164870828732314276694683509840514325358002283671 : ℝ) / 304921279935524634814251221180634108296700504186708630800000000000000000000000000
noncomputable def qEopp : ℝ := (-21340075357362058946438859076192466974979404014961117219738270535419263500365937 : ℝ) / 2378385983497092151551159525208946044714263932656327320240000000000000000000000000
noncomputable def qEorth : ℝ := (-188322112440676767251350122067157369157021129150672568216810157716037328848199199 : ℝ) / 23783859834970921515511595252089460447142639326563273202400000000000000000000000000

lemma qFinal_ha0 : 0 < qA0 := by norm_num [qA0]
lemma qFinal_ht1u : 0 < qD1 - qEopp := by norm_num [qD1, qEopp]
lemma qFinal_heg : 0 < qD1 + qEopp - 2 * qEorth := by norm_num [qD1, qEopp, qEorth]
lemma qFinal_hdet : 0 < qA0 * ((qD1 + qEopp + 4 * qEorth) / 6) - qB0 ^ 2 := by
  norm_num [qA0, qB0, qD1, qEopp, qEorth]

def s1BktR (K : ℕ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let t := s1BktZ K; ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ))
def s2BktR (K : ℕ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let t := s2BktZ K; ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ))
def pBktR : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let t := pBktZ; ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ))
def uBktR : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let t := uBktZ; ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ))
def rhoBktR : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let t := rhoBktZ; ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ))

def fvToR (t : ℤ × ℤ × ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ))

lemma qFinal_id (φ : Fin 7 → ℝ) :
    let errDiag : ℝ := (100001 * 7 * 256 * 420 : ℝ) / 10 ^ 24 * (c0 / (8 / 1000))
    c0 * (∑ i : Fin 7, φ i ^ 2)
    - (c0 ^ 2 / (179 / 100)) * (∑ i : Fin 7, φ i) ^ 2
    + c0 / 10 ^ 8 * (fiveInvQuad pBktR φ)
    - c0 / 10 ^ 14 * (fiveInvQuad uBktR φ)
    - (∑ K ∈ ([2, 4, 6, 8] : List ℕ).toFinset,
        c0 ^ 2 * (100 / (100 * (K : ℝ) + 179)) / 10 ^ 8 * (fiveInvQuad (s1BktR K) φ))
    - (∑ K ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] : List ℕ).toFinset,
        c0 ^ 2 * (1100 / (1100 * (K : ℝ) + 919)) / 10 ^ 14 * (fiveInvQuad (s2BktR K) φ))
    - (c0 / (8 / 1000)) * (100001 / 100000) / 10 ^ 24 * (fiveInvQuad rhoBktR φ)
    - errDiag * (∑ i : Fin 7, φ i ^ 2) =
    qA0 * φ 3 ^ 2 +
    2 * qB0 * φ 3 * (φ 0 + φ 1 + φ 2 + φ 4 + φ 5 + φ 6) +
    qD1 * (φ 0 ^ 2 + φ 1 ^ 2 + φ 2 ^ 2 + φ 4 ^ 2 + φ 5 ^ 2 + φ 6 ^ 2) +
    2 * qEopp * (φ 0 * φ 6 + φ 1 * φ 5 + φ 2 * φ 4) +
    2 * qEorth * ((φ 0 + φ 6) * (φ 1 + φ 5) + (φ 0 + φ 6) * (φ 2 + φ 4) + (φ 1 + φ 5) * (φ 2 + φ 4)) := by
  intro errDiag
  have h1 : ([2, 4, 6, 8] : List ℕ).toFinset = {2, 4, 6, 8} := by decide
  have h2 : ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] : List ℕ).toFinset = {2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22} := by decide
  rw [h1, h2]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true,
    fiveInvQuad, s1BktR, s2BktR, pBktR, uBktR, rhoBktR, s1BktZ, s2BktZ, pBktZ, uBktZ, rhoBktZ,
    errDiag, c0, qA0, qB0, qD1, qEopp, qEorth, Fin.sum_univ_seven]
  ring_nf


/-! ### Section 4C (Part 3): Orbit specs, equivariant evaluators, `rayleigh_bounds_2` -/

section Sector2Finish

-- 1. `rangeM` & `foldl` bridges
lemma rangeM_eq_finRange_map (n : ℕ) : FastM.rangeM n = (List.finRange n).map Fin.val := by
  have hnd1 := rangeM_nodup n
  have hnd2 : ((List.finRange n).map Fin.val).Nodup := (List.nodup_finRange n).map Fin.val_injective
  have hs1 : (FastM.rangeM n).Pairwise (· < ·) := by
    have hgo : ∀ (k : ℕ) (acc : List ℕ), acc.Pairwise (· < ·) → (∀ y ∈ acc, k ≤ y) →
        (FastM.rangeM.go k acc).Pairwise (· < ·) := fun k => by
      induction k with
      | zero => intro acc hs _; exact hs
      | succ k' ih =>
        intro acc hs hge; rw [FastM.rangeM.go]
        refine ih (k' :: acc) (List.pairwise_cons.mpr ⟨fun y hy => by have := hge y hy; omega, hs⟩) ?_
        intro y hy; rcases List.mem_cons.mp hy with rfl | hm <;> [omega; exact le_trans (Nat.le_succ _) (hge y hm)]
    exact hgo n [] List.Pairwise.nil (fun _ h => nomatch h)
  have hs2 : ((List.finRange n).map Fin.val).Pairwise (· < ·) := by
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij; simp only [List.getElem_finRange]; exact hij
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (hs1.imp le_of_lt) (hs2.imp le_of_lt)
    ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
      simp only [mem_rangeM, List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩)

lemma foldl_add_nat_eq (l : List ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    l.foldl (fun a i => a + f i) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

lemma foldl_add_int_eq {α : Type*} (l : List α) (f : α → ℤ) (acc : ℤ) :
    l.foldl (fun a i => a + f i) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

lemma foldl_sum_rangeM_eq (n : ℕ) (f : ℕ → ℕ) :
    (FastM.rangeM n).foldl (fun a i => a + f i) 0 = ∑ i : Fin n, f i.val := by
  rw [foldl_add_nat_eq, Nat.zero_add, rangeM_eq_finRange_map, List.map_map]
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1; ext i; simp

lemma foldl_sum_rangeM_int (n : ℕ) (f : ℕ → ℤ) :
    (FastM.rangeM n).foldl (fun a i => a + f i) 0 = ∑ i : Fin n, f i.val := by
  rw [foldl_add_int_eq, zero_add, rangeM_eq_finRange_map, List.map_map]
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1; ext i; simp

lemma listBeq_refl : ∀ l : List ℕ, FastM.listBeq l l = true
  | [] => rfl
  | x :: xs => by simp [FastM.listBeq, listBeq_refl xs]

lemma listBeq_iff {a b : List ℕ} : FastM.listBeq a b = true ↔ a = b :=
  ⟨listBeq_eq_true, fun h => h ▸ listBeq_refl a⟩

lemma intBeq_iff {a b : ℤ} : FastM.intBeq a b = true ↔ a = b :=
  ⟨intBeq_eq_true, fun h => by subst h; unfold FastM.intBeq; rw [sub_self]; rfl⟩

lemma intBle_iff {a b : ℤ} : FastM.intBle a b = true ↔ a ≤ b :=
  ⟨intBle_eq_true, fun h => by
    unfold FastM.intBle
    cases hd : b - a with
    | ofNat _ => rfl
    | negSucc _ => rw [Int.negSucc_eq] at hd; omega⟩

lemma list_sum_finRange_eq {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1; ext i; simp

lemma list_getD_fin {α : Type*} [Inhabited α] (l : List α) (i : Fin l.length) :
    l.getD i.val default = l[i.val] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]

-- 2. Rep well-formedness lemmas
lemma r0GetM_mem (i : Fin 2) : FastM.r0GetM i.val ∈ s0Nats := by
  have h := t_checkR0Orbs; unfold FastM.checkR0Orbs at h; simp only [Bool.and_eq_true] at h
  have hi := all_rangeM h.2 i.isLt; simp only [Bool.and_eq_true, listMem_iff, s0NatsM_eq] at hi; exact hi.1

lemma s1GetM_mem (i : Fin 7) :
    let (p, q) := FastM.s1GetM i.val; p ∈ s0Nats ∧ q ∈ outNats := by
  have h := t_checkS1Orbs; unfold FastM.checkS1Orbs at h; simp only [Bool.and_eq_true] at h
  have hi := all_rangeM h.2 i.isLt
  rcases he : FastM.s1GetM i.val with ⟨p, q⟩
  simp only [he, Bool.and_eq_true, listMem_iff, s0NatsM_eq, outNatsM_eq] at hi
  exact ⟨hi.1.1, hi.1.2⟩

lemma r1GetM_mem (i : Fin 16) :
    let (p1, p2, q, w) := FastM.r1GetM i.val
    p1 < p2 ∧ p1 ∈ s0Nats ∧ p2 ∈ s0Nats ∧ q ∈ outNats ∧ 1 ≤ w := by
  have h := t_checkR1Orbs; unfold FastM.checkR1Orbs at h; simp only [Bool.and_eq_true] at h
  have hi := all_rangeM h.2 i.isLt
  rcases he : FastM.r1GetM i.val with ⟨p1, p2, q, w⟩
  simp only [he, Bool.and_eq_true, Nat.blt_eq, listMem_iff, s0NatsM_eq, outNatsM_eq] at hi
  exact ⟨hi.1.1.1.1.1, hi.1.1.1.1.2, hi.1.1.1.2, hi.1.1.2, intBle_eq_true hi.1.2⟩

lemma t2GetM_mem (i : Fin 44) :
    let (p, q1, q2, _) := FastM.t2GetM i.val
    p ∈ s0Nats ∧ q1 < q2 ∧ q1 ∈ outNats ∧ q2 ∈ outNats := by
  have h := t_checkT2Orbs; unfold FastM.checkT2Orbs at h; simp only [Bool.and_eq_true] at h
  have hi := all_rangeM h.2 i.isLt
  rcases he : FastM.t2GetM i.val with ⟨p, q1, q2, u⟩
  simp only [he, Bool.and_eq_true, Nat.blt_eq, listMem_iff, s0NatsM_eq, outNatsM_eq] at hi
  exact ⟨hi.1.1.1.1, hi.1.1.1.2, hi.1.1.2, hi.1.2⟩

lemma s2GetM_mem (i : Fin 114) :
    let (p1, p2, q1, q2) := FastM.s2GetM i.val
    p1 < p2 ∧ p1 ∈ s0Nats ∧ p2 ∈ s0Nats ∧ q1 < q2 ∧ q1 ∈ outNats ∧ q2 ∈ outNats := by
  have h := t_checkS2Orbs; unfold FastM.checkS2Orbs at h; simp only [Bool.and_eq_true] at h
  have hi := all_rangeM h.2 i.isLt
  rcases he : FastM.s2GetM i.val with ⟨p1, p2, q1, q2⟩
  simp only [he, Bool.and_eq_true, Nat.blt_eq, listMem_iff, s0NatsM_eq, outNatsM_eq] at hi
  exact ⟨hi.1.1.1.1.1.1, hi.1.1.1.1.1.2, hi.1.1.1.1.2, hi.1.1.1.2, hi.1.1.2, hi.1.2⟩

lemma pGetM_mem (i : Fin 87) :
    let (p0, p1, p2, q, _) := FastM.pGetM i.val
    p0 ∈ s0Nats ∧ p1 < p2 ∧ p1 ∈ s0Nats ∧ p2 ∈ s0Nats ∧ q ∈ outNats := by
  have h := t_checkPOrbs; unfold FastM.checkPOrbs at h; simp only [Bool.and_eq_true] at h
  have hi := all_rangeM h.2 i.isLt
  rcases he : FastM.pGetM i.val with ⟨p0, p1, p2, q, v⟩
  simp only [he, Bool.and_eq_true, Nat.blt_eq, listMem_iff, s0NatsM_eq, outNatsM_eq] at hi
  exact ⟨hi.1.1.1.1.1, hi.1.1.1.1.2, hi.1.1.1.2, hi.1.1.2, hi.1.2⟩

-- 3. Membership & key lemmas for `mkR0`, `mkS1`, `mkR1`, `mkT2`, `mkS2`
lemma mkR0_mem_R0 {p : ℕ} (hp : p ∈ s0Nats) : mkR0 p ∈ Rsector 0 := by
  have hpm := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p hp)).mpr hp
  simp only [Rsector, mkR0, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by rw [Finset.card_erase_of_mem hpm, fermiSea_card],
         by rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _), Finset.card_empty]⟩

lemma mkS1_mem_S1 {p q : ℕ} (hp : p ∈ s0Nats) (hq : q ∈ outNats) : mkS1 p q ∈ S1set := by
  have hpm := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p hp)).mpr hp
  have hqm := (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q hq)).mpr hq
  have hm := mk_HP_mem (H := [p]) (P := [q]) (by simp [hp]) (by simp [hq])
  have hsd := sdiff_mk_HP (modeOfList [p]) (modeOfList [q]) hm.1 hm.2
  rw [← mkS1_eq_union] at hsd
  simp only [S1set, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, by rw [hsd.2]; simp [modeOfList]⟩
  unfold mkS1
  rw [Finset.card_insert_of_notMem (fun hm => hqm (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_of_mem hpm, fermiSea_card]

lemma mkR1_mem_R1 {p1 p2 q : ℕ} (hlt : p1 < p2) (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hq : q ∈ outNats) :
    mkR1 p1 p2 q ∈ Rsector 1 := by
  have h1 := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p1 hp1)).mpr hp1
  have h2 := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p2 hp2)).mpr hp2
  have hqm := (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q hq)).mpr hq
  have hne : modeOfNat p1 ≠ modeOfNat p2 := fun he =>
    absurd (modeOfNat_injOn (s0Nats_lt_all p1 hp1) (s0Nats_lt_all p2 hp2) he) (Nat.ne_of_lt hlt)
  have hm := mk_HP_mem (H := [p1, p2]) (P := [q])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by simp [hq])
  have hsd := sdiff_mk_HP (modeOfList [p1, p2]) (modeOfList [q]) hm.1 hm.2
  rw [← mkR1_eq_union] at hsd
  simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, by rw [hsd.2]; simp [modeOfList]⟩
  unfold mkR1
  rw [Finset.card_insert_of_notMem (fun hm => hqm (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, h2⟩),
      Finset.card_erase_of_mem h1, fermiSea_card]

lemma mkT2_mem_T2 {p q1 q2 : ℕ} (hp : p ∈ s0Nats) (hlt : q1 < q2) (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) :
    mkT2 p q1 q2 ∈ Tsector 2 := by
  have hpm := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p hp)).mpr hp
  have h1 := (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q1 hq1)).mpr hq1
  have h2 := (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q2 hq2)).mpr hq2
  have hne : modeOfNat q1 ≠ modeOfNat q2 := fun he =>
    absurd (modeOfNat_injOn (outNats_lt_all q1 hq1) (outNats_lt_all q2 hq2) he) (Nat.ne_of_lt hlt)
  have hm := mk_HP_mem (H := [p]) (P := [q1, q2]) (by simp [hp])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
  have hsd := sdiff_mk_HP (modeOfList [p]) (modeOfList [q1, q2]) hm.1 hm.2
  rw [← mkT2_eq_union] at hsd
  simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, by
    rw [hsd.2, card_modeOfList (by simp [Nat.ne_of_lt hlt])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact outNats_lt_all _ (by assumption))]
    rfl⟩
  unfold mkT2
  rw [Finset.card_insert_of_notMem (fun hm => by
        rcases Finset.mem_insert.mp hm with he | hm' <;> [exact hne he; exact h1 (Finset.mem_of_mem_erase hm')]),
      Finset.card_insert_of_notMem (fun hm => h2 (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_of_mem hpm, fermiSea_card]

lemma mkS2_mem_S2 {p1 p2 q1 q2 : ℕ} (hp_lt : p1 < p2) (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats)
    (hq_lt : q1 < q2) (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) :
    mkS2 p1 p2 q1 q2 ∈ S2set := by
  have h1 := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p1 hp1)).mpr hp1
  have h2 := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p2 hp2)).mpr hp2
  have h3 := (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q1 hq1)).mpr hq1
  have h4 := (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q2 hq2)).mpr hq2
  have hpn : modeOfNat p1 ≠ modeOfNat p2 := fun he =>
    absurd (modeOfNat_injOn (s0Nats_lt_all p1 hp1) (s0Nats_lt_all p2 hp2) he) (Nat.ne_of_lt hp_lt)
  have hqn : modeOfNat q1 ≠ modeOfNat q2 := fun he =>
    absurd (modeOfNat_injOn (outNats_lt_all q1 hq1) (outNats_lt_all q2 hq2) he) (Nat.ne_of_lt hq_lt)
  have hm := mk_HP_mem (H := [p1, p2]) (P := [q1, q2])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
  have hsd := sdiff_mk_HP (modeOfList [p1, p2]) (modeOfList [q1, q2]) hm.1 hm.2
  rw [← mkS2_eq_union] at hsd
  simp only [S2set, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, by
    rw [hsd.2, card_modeOfList (by simp [Nat.ne_of_lt hq_lt])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact outNats_lt_all _ (by assumption))]
    rfl⟩
  unfold mkS2
  rw [Finset.card_insert_of_notMem (fun hm => by
        rcases Finset.mem_insert.mp hm with he | hm' <;>
          [exact hqn he; exact h3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm'))]),
      Finset.card_insert_of_notMem (fun hm => h4 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpn.symm, h2⟩),
      Finset.card_erase_of_mem h1, fermiSea_card]

lemma r0_mk_key {p : ℕ} (hp : p ∈ s0Nats) : stateKey (mkR0 p) = FastM.stateKeyM [p] [] := by
  have hm := mk_HP_mem (H := [p]) (P := []) (by simp [hp]) (by simp)
  have hsd := sdiff_mk_HP (modeOfList [p]) (modeOfList []) hm.1 hm.2
  rw [← mkR0_eq_union] at hsd; unfold stateKey; rw [hsd.1, hsd.2]
  rw [sortedIdx_modeOfList_sorted (List.pairwise_singleton _ _) (by simp [s0Nats_lt_all p hp]),
      sortedIdx_modeOfList_sorted List.Pairwise.nil (by simp)]

lemma s1_mk_key {p q : ℕ} (hp : p ∈ s0Nats) (hq : q ∈ outNats) :
    stateKey (mkS1 p q) = FastM.stateKeyM [p] [q] := by
  have hm := mk_HP_mem (H := [p]) (P := [q]) (by simp [hp]) (by simp [hq])
  have hsd := sdiff_mk_HP (modeOfList [p]) (modeOfList [q]) hm.1 hm.2
  rw [← mkS1_eq_union] at hsd; unfold stateKey; rw [hsd.1, hsd.2]
  rw [sortedIdx_modeOfList_sorted (List.pairwise_singleton _ _) (by simp [s0Nats_lt_all p hp]),
      sortedIdx_modeOfList_sorted (List.pairwise_singleton _ _) (by simp [outNats_lt_all q hq])]

lemma r1_mk_key {p1 p2 q : ℕ} (hlt : p1 < p2) (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hq : q ∈ outNats) :
    stateKey (mkR1 p1 p2 q) = FastM.stateKeyM [p1, p2] [q] := by
  have hm := mk_HP_mem (H := [p1, p2]) (P := [q])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by simp [hq])
  have hsd := sdiff_mk_HP (modeOfList [p1, p2]) (modeOfList [q]) hm.1 hm.2
  rw [← mkR1_eq_union] at hsd; unfold stateKey; rw [hsd.1, hsd.2]
  rw [sortedIdx_modeOfList_sorted (by simp [hlt])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact s0Nats_lt_all _ (by assumption)),
      sortedIdx_modeOfList_sorted (List.pairwise_singleton _ _) (by simp [outNats_lt_all q hq])]

lemma t2_mk_key {p q1 q2 : ℕ} (hp : p ∈ s0Nats) (hlt : q1 < q2) (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) :
    stateKey (mkT2 p q1 q2) = FastM.stateKeyM [p] [q1, q2] := by
  have hm := mk_HP_mem (H := [p]) (P := [q1, q2]) (by simp [hp])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
  have hsd := sdiff_mk_HP (modeOfList [p]) (modeOfList [q1, q2]) hm.1 hm.2
  rw [← mkT2_eq_union] at hsd; unfold stateKey; rw [hsd.1, hsd.2]
  rw [sortedIdx_modeOfList_sorted (List.pairwise_singleton _ _) (by simp [s0Nats_lt_all p hp]),
      sortedIdx_modeOfList_sorted (by simp [hlt])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact outNats_lt_all _ (by assumption))]

lemma s2_mk_key {p1 p2 q1 q2 : ℕ} (hpl : p1 < p2) (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats)
    (hql : q1 < q2) (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) :
    stateKey (mkS2 p1 p2 q1 q2) = FastM.stateKeyM [p1, p2] [q1, q2] := by
  have hm := mk_HP_mem (H := [p1, p2]) (P := [q1, q2])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
  have hsd := sdiff_mk_HP (modeOfList [p1, p2]) (modeOfList [q1, q2]) hm.1 hm.2
  rw [← mkS2_eq_union] at hsd; unfold stateKey; rw [hsd.1, hsd.2]
  rw [sortedIdx_modeOfList_sorted (by simp [hpl])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact s0Nats_lt_all _ (by assumption)),
      sortedIdx_modeOfList_sorted (by simp [hql])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact outNats_lt_all _ (by assumption))]

lemma p_mk_key {p0 p1 p2 q : ℕ} (hp0 : p0 ∈ s0Nats) (hpl : p1 < p2) (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats)
    (hq : q ∈ outNats) :
    pKey (mkR0 p0, mkR1 p1 p2 q) = FastM.pKeyM p0 [p1, p2] q := by
  have hm0 := mk_HP_mem (H := [p0]) (P := []) (by simp [hp0]) (by simp)
  have hs0 := sdiff_mk_HP (modeOfList [p0]) (modeOfList []) hm0.1 hm0.2
  rw [← mkR0_eq_union] at hs0
  have hm1 := mk_HP_mem (H := [p1, p2]) (P := [q])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by simp [hq])
  have hs1 := sdiff_mk_HP (modeOfList [p1, p2]) (modeOfList [q]) hm1.1 hm1.2
  rw [← mkR1_eq_union] at hs1
  unfold pKey; rw [hs0.1, hs1.1, hs1.2]
  rw [sortedIdx_modeOfList_sorted (List.pairwise_singleton _ _) (by simp [s0Nats_lt_all p0 hp0]),
      sortedIdx_modeOfList_sorted (List.pairwise_singleton _ _) (by simp [outNats_lt_all q hq]),
      sortedIdx_modeOfList_sorted (by simp [hpl])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact s0Nats_lt_all _ (by assumption))]

lemma stabCountHP1_eq_card (lH lP : List ℕ)
    (hsH : lH.Pairwise (· < ·)) (hsP : lP.Pairwise (· < ·))
    (hH : ∀ x ∈ lH, x ∈ s0Nats) (hP : ∀ x ∈ lP, x ∈ outNats) :
    FastM.stabCountHP1 lH lP =
    ((Finset.univ : Finset (Fin 48)).filter fun g =>
      actS g ((fermiSea \ modeOfList lH) ∪ modeOfList lP) = (fermiSea \ modeOfList lH) ∪ modeOfList lP).card := by
  unfold FastM.stabCountHP1
  refine (foldl_count_eq_card (p := fun g => FastM.listBeq (FastM.insertSort (lH.map (FastM.ohNatM g))) lH && FastM.listBeq (FastM.insertSort (lP.map (FastM.ohNatM g))) lP)).trans ?_
  congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, listBeq_iff]
  have hm := mk_HP_mem hH hP
  have hsd := sdiff_mk_HP (modeOfList lH) (modeOfList lP) hm.1 hm.2
  rw [actS_eq_iff_HP, hsd.1, hsd.2,
      actS_modeOfList_eq_iff g hsH hsH (fun x hx => s0Nats_lt_all x (hH x hx)) (fun x hx => s0Nats_lt_all x (hH x hx)),
      actS_modeOfList_eq_iff g hsP hsP (fun x hx => outNats_lt_all x (hP x hx)) (fun x hx => outNats_lt_all x (hP x hx))]

lemma stabCountP_eq_card (p0 : ℕ) (lH : List ℕ) (q : ℕ)
    (hp0 : p0 ∈ s0Nats) (hsH : lH.Pairwise (· < ·)) (hH : ∀ x ∈ lH, x ∈ s0Nats) (hq : q ∈ outNats) :
    FastM.stabCountP p0 lH q =
    ((Finset.univ : Finset (Fin 48)).filter fun g =>
      actS g (mkR0 p0) = mkR0 p0 ∧
      actS g ((fermiSea \ modeOfList lH) ∪ modeOfList [q]) = (fermiSea \ modeOfList lH) ∪ modeOfList [q]).card := by
  unfold FastM.stabCountP
  refine (foldl_count_eq_card (p := fun g => Nat.beq (FastM.ohNatM g p0) p0 && FastM.listBeq (FastM.insertSort (lH.map (FastM.ohNatM g))) lH && Nat.beq (FastM.ohNatM g q) q)).trans ?_
  congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Nat.beq_eq, listBeq_iff]
  have hm0 := mk_HP_mem (H := [p0]) (P := []) (by simp [hp0]) (by simp)
  have hs0 := sdiff_mk_HP (modeOfList [p0]) (modeOfList []) hm0.1 hm0.2
  rw [← mkR0_eq_union] at hs0
  have hm1 := mk_HP_mem hH (P := [q]) (by simp [hq])
  have hs1 := sdiff_mk_HP (modeOfList lH) (modeOfList [q]) hm1.1 hm1.2
  have h0_iff : FastM.ohNatM g.val p0 = p0 ↔ actS g (mkR0 p0) = mkR0 p0 := by
    rw [actS_eq_iff_HP, hs0.1, hs0.2,
        actS_modeOfList_eq_iff g (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
          (by simp [s0Nats_lt_all p0 hp0]) (by simp [s0Nats_lt_all p0 hp0]),
        actS_modeOfList_eq_iff g List.Pairwise.nil List.Pairwise.nil (by simp) (by simp)]
    simp [FastM.insertSort, FastM.insertNat]
  have h1_iff : (FastM.insertSort (lH.map (FastM.ohNatM g.val)) = lH ∧ FastM.ohNatM g.val q = q) ↔
      actS g ((fermiSea \ modeOfList lH) ∪ modeOfList [q]) = (fermiSea \ modeOfList lH) ∪ modeOfList [q] := by
    rw [actS_eq_iff_HP, hs1.1, hs1.2,
        actS_modeOfList_eq_iff g hsH hsH (fun x hx => s0Nats_lt_all x (hH x hx)) (fun x hx => s0Nats_lt_all x (hH x hx)),
        actS_modeOfList_eq_iff g (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
          (by simp [outNats_lt_all q hq]) (by simp [outNats_lt_all q hq])]
    simp [FastM.insertSort, FastM.insertNat]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨h0_iff.mp a, h1_iff.mp ⟨b, c⟩⟩,
         fun ⟨a, b⟩ => let ⟨b1, b2⟩ := h1_iff.mpr b; ⟨⟨h0_iff.mpr a, b1⟩, b2⟩⟩

-- 4. Fixed complete `orbit_both` (returns sum compression AND orbit coverage!)
lemma orbit_both {α : Type*} [DecidableEq α] (X : Finset α)
    (act : Fin 48 → α → α)
    (hone : ∀ x, act 0 x = x)
    (hmul : ∀ g h x, act (ohMul g h) x = act g (act h x))
    (hmem : ∀ g x, x ∈ X → act g x ∈ X)
    (key : α → ℕ)
    (hkey : ∀ g x, x ∈ X → key (act g x) = key x)
    (orbs : List (α × ℕ))
    (hrep_mem : ∀ e ∈ orbs, e.1 ∈ X)
    (hkeys_nd : (orbs.map fun e => key e.1).Nodup)
    (hstab : ∀ e ∈ orbs, e.2 * ((Finset.univ : Finset (Fin 48)).filter fun g => act g e.1 = e.1).card = 48)
    (hsum_sz : (orbs.map Prod.snd).sum = X.card) :
    (∀ f : α → ℝ, (∀ g x, x ∈ X → f (act g x) = f x) →
      ∑ x ∈ X, f x = (orbs.map fun e => (e.2 : ℝ) * f e.1).sum) ∧
    (∀ x ∈ X, ∃ e ∈ orbs, ∃ g : Fin 48, act g x = e.1) := by
  let orb (r : α) : Finset α := Finset.univ.image fun g => act g r
  have horb_sub : ∀ r ∈ X, orb r ⊆ X := by
    intro r hr y hy; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy; exact hmem g r hr
  have horb_card : ∀ e ∈ orbs, (orb e.1).card = e.2 := by
    intro e he; set r := e.1; set st := ((Finset.univ : Finset (Fin 48)).filter fun g => act g r = r).card
    have hfib : ∀ y ∈ orb r, ((Finset.univ : Finset (Fin 48)).filter fun g => act g r = y).card = st := by
      intro y hy; obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp hy
      apply Finset.card_bij (fun g _ => ohMul (ohInv g0) g)
      · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rw [hmul, hg, ← hmul, ohMul_inv_left, hone]
      · intro g1 _ g2 _ h; exact (ohMulLeftEquiv (ohInv g0)).injective h
      · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        exact ⟨ohMul g0 h, by rw [hmul, hh], by rw [← ohMul_assoc, ohMul_inv_left, ohOne_mul]⟩
    have h48 : 48 = (orb r).card * st := by
      calc 48 = (Finset.univ : Finset (Fin 48)).card := by simp
        _ = ∑ y ∈ orb r, ((Finset.univ : Finset (Fin 48)).filter fun g => act g r = y).card := by
            rw [← Finset.card_eq_sum_card_image]
        _ = ∑ _y ∈ orb r, st := Finset.sum_congr rfl hfib
        _ = (orb r).card * st := by rw [Finset.sum_const, smul_eq_mul]
    have hst_pos : 0 < st := Finset.card_pos.mpr ⟨0, by simp [hone]⟩
    have := hstab e he; nlinarith
  have hkey_orb : ∀ r ∈ X, ∀ y ∈ orb r, key y = key r := by
    intro r hr y hy; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy; exact hkey g r hr
  have hcov_card : ∀ (ls : List (α × ℕ)),
      (∀ e ∈ ls, e ∈ orbs) →
      (ls.map fun e => key e.1).Nodup →
      (ls.foldr (fun e acc => orb e.1 ∪ acc) ∅).card = (ls.map Prod.snd).sum ∧
      (∀ y ∈ ls.foldr (fun e acc => orb e.1 ∪ acc) ∅, ∃ e ∈ ls, y ∈ orb e.1) := by
    intro ls; induction ls with
    | nil => intro _ _; simp
    | cons e rest ih =>
      intro hsub hnd; rw [List.map_cons, List.nodup_cons] at hnd
      have ih' := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hnd.2
      have hdisj : Disjoint (orb e.1) (rest.foldr (fun e acc => orb e.1 ∪ acc) ∅) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        obtain ⟨e', he', hye'⟩ := ih'.2 y hy2
        have k1 := hkey_orb e.1 (hrep_mem e (hsub e (List.mem_cons_self ..))) y hy1
        have k2 := hkey_orb e'.1 (hrep_mem e' (hsub e' (List.mem_cons_of_mem _ he'))) y hye'
        exact hnd.1 (List.mem_map.mpr ⟨e', he', k2.symm.trans k1⟩)
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      refine ⟨by rw [Finset.card_union_of_disjoint hdisj, horb_card e (hsub e (List.mem_cons_self ..)), ih'.1], ?_⟩
      intro y hy; rcases Finset.mem_union.mp hy with h1 | h2
      · exact ⟨e, List.mem_cons_self .., h1⟩
      · obtain ⟨e', he', hye'⟩ := ih'.2 y h2; exact ⟨e', List.mem_cons_of_mem _ he', hye'⟩
  have hdu := hcov_card orbs (fun _ h => h) hkeys_nd
  have hunion_sub : orbs.foldr (fun e acc => orb e.1 ∪ acc) ∅ ⊆ X := by
    have : ∀ (rs : List (α × ℕ)), (∀ e ∈ rs, e.1 ∈ X) → rs.foldr (fun e acc => orb e.1 ∪ acc) ∅ ⊆ X := by
      intro rs; induction rs with
      | nil => intro _; simp
      | cons a as iha =>
        intro hs; simp only [List.foldr_cons]
        exact Finset.union_subset (horb_sub a.1 (hs a (List.mem_cons_self ..)))
          (iha (fun x hx => hs x (List.mem_cons_of_mem _ hx)))
    exact this orbs hrep_mem
  have heqX : orbs.foldr (fun e acc => orb e.1 ∪ acc) ∅ = X :=
    Finset.eq_of_subset_of_card_le hunion_sub (by rw [hdu.1, hsum_sz])
  constructor
  · intro f hf
    have horb_sum : ∀ e ∈ orbs, ∑ y ∈ orb e.1, f y = (e.2 : ℝ) * f e.1 := by
      intro e he
      have : ∀ y ∈ orb e.1, f y = f e.1 := by
        intro y hy; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy; exact hf g e.1 (hrep_mem e he)
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, horb_card e he]
    have hsum : ∀ (ls : List (α × ℕ)), (∀ e ∈ ls, e ∈ orbs) → (ls.map fun e => key e.1).Nodup →
        ∑ y ∈ ls.foldr (fun e acc => orb e.1 ∪ acc) ∅, f y = (ls.map fun e => (e.2 : ℝ) * f e.1).sum := by
      intro ls; induction ls with
      | nil => intro _ _; simp
      | cons e rest ih =>
        intro hsub hnd; rw [List.map_cons, List.nodup_cons] at hnd
        have ih' := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hnd.2
        have hcc := hcov_card rest (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hnd.2
        have hdisj : Disjoint (orb e.1) (rest.foldr (fun e acc => orb e.1 ∪ acc) ∅) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          obtain ⟨e', he', hye'⟩ := hcc.2 y hy2
          have k1 := hkey_orb e.1 (hrep_mem e (hsub e (List.mem_cons_self ..))) y hy1
          have k2 := hkey_orb e'.1 (hrep_mem e' (hsub e' (List.mem_cons_of_mem _ he'))) y hye'
          exact hnd.1 (List.mem_map.mpr ⟨e', he', k2.symm.trans k1⟩)
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        rw [Finset.sum_union hdisj, horb_sum e (hsub e (List.mem_cons_self ..)), ih']
    rw [← heqX, hsum orbs (fun _ h => h) hkeys_nd]
  · intro x hx
    obtain ⟨e, he, hxe⟩ := hdu.2 x (heqX.symm ▸ hx)
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp hxe
    exact ⟨e, he, ohInv g, by rw [← hg, ← hmul, ohMul_inv_left, hone]⟩

lemma stateKey_inv_of_card {X : Finset Mode} (hHl : (fermiSea \ X).card ≤ 2) (hPl : (X \ fermiSea).card ≤ 2)
    (g : Fin 48) : stateKey (actS g X) = stateKey X :=
  stateKey_ohInvariant g hHl hPl

lemma card_sdiff_fermiSea_of_cards {X : Finset Mode} {c k : ℕ} (hXc : X.card = c) (hPc : (X \ fermiSea).card = k) :
    (fermiSea \ X).card = 7 + k - c := by
  have h1 := Finset.card_sdiff_add_card_inter X fermiSea
  have h2 := Finset.card_sdiff_add_card_inter fermiSea X
  rw [Finset.inter_comm] at h2; rw [hXc, hPc] at h1; rw [fermiSea_card] at h2; omega

-- 5. All 6 orbit specifications (key nodup + sum compression + coverage + stabilizer!)
lemma r0_rep_mem (i : Fin 2) : r0Rep i ∈ Rsector 0 := mkR0_mem_R0 (r0GetM_mem i)
lemma s1_rep_mem (i : Fin 7) : s1Rep i ∈ S1set := by
  rcases h : FastM.s1GetM i.val with ⟨p, q⟩
  have hm := s1GetM_mem i; simp only [h] at hm; simp only [s1Rep, h]; exact mkS1_mem_S1 hm.1 hm.2
lemma r1_rep_mem (i : Fin 16) : r1Rep i ∈ Rsector 1 := by
  rcases h : FastM.r1GetM i.val with ⟨p1, p2, q, w⟩
  have hm := r1GetM_mem i; simp only [h] at hm; simp only [r1Rep, h]; exact mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1
lemma t2_rep_mem (i : Fin 44) : t2Rep i ∈ Tsector 2 := by
  rcases h : FastM.t2GetM i.val with ⟨p, q1, q2, u⟩
  have hm := t2GetM_mem i; simp only [h] at hm; simp only [t2Rep, h]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
lemma s2_rep_mem (i : Fin 114) : s2Rep i ∈ S2set := by
  rcases h : FastM.s2GetM i.val with ⟨p1, p2, q1, q2⟩
  have hm := s2GetM_mem i; simp only [h] at hm; simp only [s2Rep, h]
  exact mkS2_mem_S2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
lemma p_rep_mem (i : Fin 87) : pRep i ∈ Rsector 0 ×ˢ Rsector 1 := by
  rcases h : FastM.pGetM i.val with ⟨p0, p1, p2, q, v⟩
  have hm := pGetM_mem i; simp only [h] at hm; simp only [pRep, h, Finset.mem_product]
  exact ⟨mkR0_mem_R0 hm.1, mkR1_mem_R1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2⟩
lemma p_rep_mem1 (i : Fin 87) : (pRep i).1 ∈ Rsector 0 := by
  rcases h : FastM.pGetM i.val with ⟨p0, p1, p2, q, v⟩
  have hm := pGetM_mem i; simp only [h] at hm; simp only [pRep, h]; exact mkR0_mem_R0 hm.1
lemma p_rep_mem2 (i : Fin 87) : (pRep i).2 ∈ Rsector 1 := by
  rcases h : FastM.pGetM i.val with ⟨p0, p1, p2, q, v⟩
  have hm := pGetM_mem i; simp only [h] at hm; simp only [pRep, h]
  exact mkR1_mem_R1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2

lemma r0_keys_nd : ((List.finRange 2).map fun i => stateKey (r0Rep i)).Nodup := by
  have hc := t_checkR0Orbs; unfold FastM.checkR0Orbs at hc; simp only [Bool.and_eq_true] at hc
  have hnd := checkKeysStrict_nodup hc.1.1; rw [rangeM_eq_finRange_map, List.map_map] at hnd
  have heq : ((List.finRange 2).map fun i => stateKey (r0Rep i)) =
      (List.finRange 2).map ((fun i => FastM.stateKeyM [FastM.r0GetM i] []) ∘ Fin.val) :=
    List.map_congr_left fun i _ => r0_mk_key (r0GetM_mem i)
  rwa [heq]

lemma s1_keys_nd : ((List.finRange 7).map fun i => stateKey (s1Rep i)).Nodup := by
  have hc := t_checkS1Orbs; unfold FastM.checkS1Orbs at hc; simp only [Bool.and_eq_true] at hc
  have hnd := checkKeysStrict_nodup hc.1.1; rw [rangeM_eq_finRange_map, List.map_map] at hnd
  have heq : ((List.finRange 7).map fun i => stateKey (s1Rep i)) =
      (List.finRange 7).map ((fun i => let (p, q) := FastM.s1GetM i; FastM.stateKeyM [p] [q]) ∘ Fin.val) :=
    List.map_congr_left fun i _ => by
      dsimp only [Function.comp, s1Rep]; rcases h : FastM.s1GetM i.val with ⟨p, q⟩
      have hm := s1GetM_mem i; simp only [h] at hm; exact s1_mk_key hm.1 hm.2
  rwa [heq]

lemma r1_keys_nd : ((List.finRange 16).map fun i => stateKey (r1Rep i)).Nodup := by
  have hc := t_checkR1Orbs; unfold FastM.checkR1Orbs at hc; simp only [Bool.and_eq_true] at hc
  have hnd := checkKeysStrict_nodup hc.1.1; rw [rangeM_eq_finRange_map, List.map_map] at hnd
  have heq : ((List.finRange 16).map fun i => stateKey (r1Rep i)) =
      (List.finRange 16).map ((fun i => let (p1, p2, q, _) := FastM.r1GetM i; FastM.stateKeyM [p1, p2] [q]) ∘ Fin.val) :=
    List.map_congr_left fun i _ => by
      dsimp only [Function.comp, r1Rep]; rcases h : FastM.r1GetM i.val with ⟨p1, p2, q, w⟩
      have hm := r1GetM_mem i; simp only [h] at hm; exact r1_mk_key hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1
  rwa [heq]

lemma t2_keys_nd : ((List.finRange 44).map fun i => stateKey (t2Rep i)).Nodup := by
  have hc := t_checkT2Orbs; unfold FastM.checkT2Orbs at hc; simp only [Bool.and_eq_true] at hc
  have hnd := checkKeysStrict_nodup hc.1.1; rw [rangeM_eq_finRange_map, List.map_map] at hnd
  have heq : ((List.finRange 44).map fun i => stateKey (t2Rep i)) =
      (List.finRange 44).map ((fun i => let (p, q1, q2, _) := FastM.t2GetM i; FastM.stateKeyM [p] [q1, q2]) ∘ Fin.val) :=
    List.map_congr_left fun i _ => by
      dsimp only [Function.comp, t2Rep]; rcases h : FastM.t2GetM i.val with ⟨p, q1, q2, u⟩
      have hm := t2GetM_mem i; simp only [h] at hm; exact t2_mk_key hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [heq]

lemma s2_keys_nd : ((List.finRange 114).map fun i => stateKey (s2Rep i)).Nodup := by
  have hc := t_checkS2Orbs; unfold FastM.checkS2Orbs at hc; simp only [Bool.and_eq_true] at hc
  have hnd := checkKeysStrict_nodup hc.1.1; rw [rangeM_eq_finRange_map, List.map_map] at hnd
  have heq : ((List.finRange 114).map fun i => stateKey (s2Rep i)) =
      (List.finRange 114).map ((fun i => let (p1, p2, q1, q2) := FastM.s2GetM i; FastM.stateKeyM [p1, p2] [q1, q2]) ∘ Fin.val) :=
    List.map_congr_left fun i _ => by
      dsimp only [Function.comp, s2Rep]; rcases h : FastM.s2GetM i.val with ⟨p1, p2, q1, q2⟩
      have hm := s2GetM_mem i; simp only [h] at hm
      exact s2_mk_key hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
  rwa [heq]

lemma p_keys_nd : ((List.finRange 87).map fun i => pKey (pRep i)).Nodup := by
  have hc := t_checkPOrbs; unfold FastM.checkPOrbs at hc; simp only [Bool.and_eq_true] at hc
  have hnd := checkKeysStrict_nodup hc.1.1; rw [rangeM_eq_finRange_map, List.map_map] at hnd
  have heq : ((List.finRange 87).map fun i => pKey (pRep i)) =
      (List.finRange 87).map ((fun i => let (p0, p1, p2, q, _) := FastM.pGetM i; FastM.pKeyM p0 [p1, p2] q) ∘ Fin.val) :=
    List.map_congr_left fun i _ => by
      dsimp only [Function.comp, pRep]; rcases h : FastM.pGetM i.val with ⟨p0, p1, p2, q, v⟩
      have hm := pGetM_mem i; simp only [h] at hm; exact p_mk_key hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
  rwa [heq]

lemma r0_stab (i : Fin 2) :
    FastM.r0SzM i.val * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g (r0Rep i) = r0Rep i).card = 48 := by
  have hc := t_checkR0Orbs; unfold FastM.checkR0Orbs at hc; simp only [Bool.and_eq_true] at hc
  have hi := all_rangeM hc.2 i.isLt; simp only [Bool.and_eq_true, Nat.beq_eq] at hi
  have hs := stabCountHP1_eq_card [FastM.r0GetM i.val] [] (List.pairwise_singleton _ _) List.Pairwise.nil
    (by simp [r0GetM_mem i]) (by simp)
  rw [← mkR0_eq_union] at hs; change FastM.r0SzM i.val * _ = 48
  rw [show r0Rep i = mkR0 (FastM.r0GetM i.val) from rfl, ← hs]; exact hi.2

lemma s1_stab (i : Fin 7) :
    FastM.s1SzM i.val * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g (s1Rep i) = s1Rep i).card = 48 := by
  have hc := t_checkS1Orbs; unfold FastM.checkS1Orbs at hc; simp only [Bool.and_eq_true] at hc
  have hi := all_rangeM hc.2 i.isLt
  rcases h : FastM.s1GetM i.val with ⟨p, q⟩
  have hm := s1GetM_mem i; simp only [h] at hm hi; simp only [Bool.and_eq_true, Nat.beq_eq] at hi
  have hs := stabCountHP1_eq_card [p] [q] (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
    (by simp [hm.1]) (by simp [hm.2])
  rw [← mkS1_eq_union] at hs; simp only [s1Rep, h]; rw [← hs]; exact hi.2

lemma r1_stab (i : Fin 16) :
    FastM.r1SzM i.val * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g (r1Rep i) = r1Rep i).card = 48 := by
  have hc := t_checkR1Orbs; unfold FastM.checkR1Orbs at hc; simp only [Bool.and_eq_true] at hc
  have hi := all_rangeM hc.2 i.isLt
  rcases h : FastM.r1GetM i.val with ⟨p1, p2, q, w⟩
  have hm := r1GetM_mem i; simp only [h] at hm hi; simp only [Bool.and_eq_true, Nat.beq_eq] at hi
  have hs := stabCountHP1_eq_card [p1, p2] [q] (by simp [hm.1]) (List.pairwise_singleton _ _)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.1; exact hm.2.2.1]) (by simp [hm.2.2.2.1])
  rw [← mkR1_eq_union] at hs; simp only [r1Rep, h]; rw [← hs]; exact hi.2

lemma t2_stab (i : Fin 44) :
    FastM.t2SzM i.val * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g (t2Rep i) = t2Rep i).card = 48 := by
  have hc := t_checkT2Orbs; unfold FastM.checkT2Orbs at hc; simp only [Bool.and_eq_true] at hc
  have hi := all_rangeM hc.2 i.isLt
  rcases h : FastM.t2GetM i.val with ⟨p, q1, q2, u⟩
  have hm := t2GetM_mem i; simp only [h] at hm hi; simp only [Bool.and_eq_true, Nat.beq_eq] at hi
  have hs := stabCountHP1_eq_card [p] [q1, q2] (List.pairwise_singleton _ _) (by simp [hm.2.1])
    (by simp [hm.1]) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.2.1; exact hm.2.2.2])
  rw [← mkT2_eq_union] at hs; simp only [t2Rep, h]; rw [← hs]; exact hi.2

lemma s2_stab (i : Fin 114) :
    FastM.s2SzM i.val * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g (s2Rep i) = s2Rep i).card = 48 := by
  have hc := t_checkS2Orbs; unfold FastM.checkS2Orbs at hc; simp only [Bool.and_eq_true] at hc
  have hi := all_rangeM hc.2 i.isLt
  rcases h : FastM.s2GetM i.val with ⟨p1, p2, q1, q2⟩
  have hm := s2GetM_mem i; simp only [h] at hm hi; simp only [Bool.and_eq_true, Nat.beq_eq] at hi
  have hs := stabCountHP1_eq_card [p1, p2] [q1, q2] (by simp [hm.1]) (by simp [hm.2.2.2.1])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.1; exact hm.2.2.1])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.2.2.2.1; exact hm.2.2.2.2.2])
  rw [← mkS2_eq_union] at hs; simp only [s2Rep, h]; rw [← hs]; exact hi.2

lemma p_stab (i : Fin 87) :
    FastM.pSzM i.val * ((Finset.univ : Finset (Fin 48)).filter fun g =>
      actS g (pRep i).1 = (pRep i).1 ∧ actS g (pRep i).2 = (pRep i).2).card = 48 := by
  have hc := t_checkPOrbs; unfold FastM.checkPOrbs at hc; simp only [Bool.and_eq_true] at hc
  have hi := all_rangeM hc.2 i.isLt
  rcases h : FastM.pGetM i.val with ⟨p0, p1, p2, q, v⟩
  have hm := pGetM_mem i; simp only [h] at hm hi; simp only [Bool.and_eq_true, Nat.beq_eq] at hi
  have hs := stabCountP_eq_card p0 [p1, p2] q hm.1 (by simp [hm.2.1])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.2.1; exact hm.2.2.2.1]) hm.2.2.2.2
  rw [← mkR1_eq_union] at hs; simp only [pRep, h]; rw [← hs]; exact hi.2

lemma r0_orbit_spec :
    (∀ f : Finset Mode → ℝ, (∀ g x, x ∈ Rsector 0 → f (actS g x) = f x) →
      ∑ x ∈ Rsector 0, f x = ∑ i : Fin 2, (FastM.r0SzM i.val : ℝ) * f (r0Rep i)) ∧
    (∀ x ∈ Rsector 0, ∃ i : Fin 2, ∃ g : Fin 48, actS g x = r0Rep i) := by
  have hc := t_checkR0Orbs; unfold FastM.checkR0Orbs at hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  have hrep : ∀ e ∈ r0OrbsList, e.1 ∈ Rsector 0 := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact r0_rep_mem i
  have hnd : (r0OrbsList.map fun e => stateKey e.1).Nodup := by
    unfold r0OrbsList; rw [List.map_map]; exact r0_keys_nd
  have hst : ∀ e ∈ r0OrbsList, e.2 * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g e.1 = e.1).card = 48 := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact r0_stab i
  have hsz : (r0OrbsList.map Prod.snd).sum = (Rsector 0).card := by
    rw [Rsector0_card, ← hc.1.2, foldl_sum_rangeM_eq]
    unfold r0OrbsList; rw [List.map_map]
    exact list_sum_finRange_eq 2 (fun i => FastM.r0SzM i.val)
  have hb := orbit_both (Rsector 0) actS actS_one actS_mul (fun g x hx => actS_mem_Rsector g hx)
    stateKey
    (fun g x hx => by
      simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact stateKey_ohInvariant g (by have := card_sdiff_fermiSea_of_cards hx.1 hx.2; omega) (by omega))
    r0OrbsList hrep hnd hst hsz
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · rw [hb.1 f hf]; unfold r0OrbsList; rw [List.map_map]
    exact list_sum_finRange_eq 2 (fun i => (FastM.r0SzM i.val : ℝ) * f (r0Rep i))
  · obtain ⟨e, he, g, hg⟩ := hb.2 x hx; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi] at hg; exact ⟨i, g, hg⟩

lemma s1_orbit_spec :
    (∀ f : Finset Mode → ℝ, (∀ g x, x ∈ S1set → f (actS g x) = f x) →
      ∑ x ∈ S1set, f x = ∑ i : Fin 7, (FastM.s1SzM i.val : ℝ) * f (s1Rep i)) ∧
    (∀ x ∈ S1set, ∃ i : Fin 7, ∃ g : Fin 48, actS g x = s1Rep i) := by
  have hc := t_checkS1Orbs; unfold FastM.checkS1Orbs at hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  have hrep : ∀ e ∈ s1OrbsList, e.1 ∈ S1set := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact s1_rep_mem i
  have hnd : (s1OrbsList.map fun e => stateKey e.1).Nodup := by
    unfold s1OrbsList; rw [List.map_map]; exact s1_keys_nd
  have hst : ∀ e ∈ s1OrbsList, e.2 * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g e.1 = e.1).card = 48 := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact s1_stab i
  have hsz : (s1OrbsList.map Prod.snd).sum = S1set.card := by
    rw [S1set_card, ← hc.1.2, foldl_sum_rangeM_eq]
    unfold s1OrbsList; rw [List.map_map]
    exact list_sum_finRange_eq 7 (fun i => FastM.s1SzM i.val)
  have hb := orbit_both S1set actS actS_one actS_mul actS_mem_S1set
    stateKey
    (fun g x hx => by
      simp only [S1set, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact stateKey_ohInvariant g (by have := card_sdiff_fermiSea_of_cards hx.1 hx.2; omega) (by omega))
    s1OrbsList hrep hnd hst hsz
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · rw [hb.1 f hf]; unfold s1OrbsList; rw [List.map_map]
    exact list_sum_finRange_eq 7 (fun i => (FastM.s1SzM i.val : ℝ) * f (s1Rep i))
  · obtain ⟨e, he, g, hg⟩ := hb.2 x hx; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi] at hg; exact ⟨i, g, hg⟩

lemma r1_orbit_spec :
    (∀ f : Finset Mode → ℝ, (∀ g x, x ∈ Rsector 1 → f (actS g x) = f x) →
      ∑ x ∈ Rsector 1, f x = ∑ i : Fin 16, (FastM.r1SzM i.val : ℝ) * f (r1Rep i)) ∧
    (∀ x ∈ Rsector 1, ∃ i : Fin 16, ∃ g : Fin 48, actS g x = r1Rep i) := by
  have hc := t_checkR1Orbs; unfold FastM.checkR1Orbs at hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  have hrep : ∀ e ∈ r1OrbsList, e.1 ∈ Rsector 1 := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact r1_rep_mem i
  have hnd : (r1OrbsList.map fun e => stateKey e.1).Nodup := by
    unfold r1OrbsList; rw [List.map_map]; exact r1_keys_nd
  have hst : ∀ e ∈ r1OrbsList, e.2 * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g e.1 = e.1).card = 48 := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact r1_stab i
  have hsz : (r1OrbsList.map Prod.snd).sum = (Rsector 1).card := by
    rw [Rsector1_card, ← hc.1.2, foldl_sum_rangeM_eq]
    unfold r1OrbsList; rw [List.map_map]
    exact list_sum_finRange_eq 16 (fun i => FastM.r1SzM i.val)
  have hb := orbit_both (Rsector 1) actS actS_one actS_mul (fun g x hx => actS_mem_Rsector g hx)
    stateKey
    (fun g x hx => by
      simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact stateKey_ohInvariant g (by have := card_sdiff_fermiSea_of_cards hx.1 hx.2; omega) (by omega))
    r1OrbsList hrep hnd hst hsz
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · rw [hb.1 f hf]; unfold r1OrbsList; rw [List.map_map]
    exact list_sum_finRange_eq 16 (fun i => (FastM.r1SzM i.val : ℝ) * f (r1Rep i))
  · obtain ⟨e, he, g, hg⟩ := hb.2 x hx; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi] at hg; exact ⟨i, g, hg⟩

lemma t2_orbit_spec :
    (∀ f : Finset Mode → ℝ, (∀ g x, x ∈ Tsector 2 → f (actS g x) = f x) →
      ∑ x ∈ Tsector 2, f x = ∑ i : Fin 44, (FastM.t2SzM i.val : ℝ) * f (t2Rep i)) ∧
    (∀ x ∈ Tsector 2, ∃ i : Fin 44, ∃ g : Fin 48, actS g x = t2Rep i) := by
  have hc := t_checkT2Orbs; unfold FastM.checkT2Orbs at hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  have hrep : ∀ e ∈ t2OrbsList, e.1 ∈ Tsector 2 := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact t2_rep_mem i
  have hnd : (t2OrbsList.map fun e => stateKey e.1).Nodup := by
    unfold t2OrbsList; rw [List.map_map]; exact t2_keys_nd
  have hst : ∀ e ∈ t2OrbsList, e.2 * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g e.1 = e.1).card = 48 := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact t2_stab i
  have hsz : (t2OrbsList.map Prod.snd).sum = (Tsector 2).card := by
    rw [Tsector2_card, ← hc.1.2, foldl_sum_rangeM_eq]
    unfold t2OrbsList; rw [List.map_map]
    exact list_sum_finRange_eq 44 (fun i => FastM.t2SzM i.val)
  have hb := orbit_both (Tsector 2) actS actS_one actS_mul (fun g x hx => actS_mem_Tsector g hx)
    stateKey
    (fun g x hx => by
      simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact stateKey_ohInvariant g (by have := card_sdiff_fermiSea_of_cards hx.1 hx.2; omega) (by omega))
    t2OrbsList hrep hnd hst hsz
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · rw [hb.1 f hf]; unfold t2OrbsList; rw [List.map_map]
    exact list_sum_finRange_eq 44 (fun i => (FastM.t2SzM i.val : ℝ) * f (t2Rep i))
  · obtain ⟨e, he, g, hg⟩ := hb.2 x hx; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi] at hg; exact ⟨i, g, hg⟩

lemma s2_orbit_spec :
    (∀ f : Finset Mode → ℝ, (∀ g x, x ∈ S2set → f (actS g x) = f x) →
      ∑ x ∈ S2set, f x = ∑ i : Fin 114, (FastM.s2SzM i.val : ℝ) * f (s2Rep i)) ∧
    (∀ x ∈ S2set, ∃ i : Fin 114, ∃ g : Fin 48, actS g x = s2Rep i) := by
  have hc := t_checkS2Orbs; unfold FastM.checkS2Orbs at hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  have hrep : ∀ e ∈ s2OrbsList, e.1 ∈ S2set := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact s2_rep_mem i
  have hnd : (s2OrbsList.map fun e => stateKey e.1).Nodup := by
    unfold s2OrbsList; rw [List.map_map]; exact s2_keys_nd
  have hst : ∀ e ∈ s2OrbsList, e.2 * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g e.1 = e.1).card = 48 := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact s2_stab i
  have hsz : (s2OrbsList.map Prod.snd).sum = S2set.card := by
    rw [S2set_card, ← hc.1.2, foldl_sum_rangeM_eq]
    unfold s2OrbsList; rw [List.map_map]
    exact list_sum_finRange_eq 114 (fun i => FastM.s2SzM i.val)
  have hb := orbit_both S2set actS actS_one actS_mul actS_mem_S2set
    stateKey
    (fun g x hx => by
      simp only [S2set, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact stateKey_ohInvariant g (by have := card_sdiff_fermiSea_of_cards hx.1 hx.2; omega) (by omega))
    s2OrbsList hrep hnd hst hsz
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · rw [hb.1 f hf]; unfold s2OrbsList; rw [List.map_map]
    exact list_sum_finRange_eq 114 (fun i => (FastM.s2SzM i.val : ℝ) * f (s2Rep i))
  · obtain ⟨e, he, g, hg⟩ := hb.2 x hx; rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi] at hg; exact ⟨i, g, hg⟩

lemma orbit_both_fin {α : Type*} [DecidableEq α] (m : ℕ) (X : Finset α)
    (act : Fin 48 → α → α)
    (hone : ∀ x, act 0 x = x)
    (hmul : ∀ g h x, act (ohMul g h) x = act g (act h x))
    (hmem : ∀ g x, x ∈ X → act g x ∈ X)
    (key : α → ℕ)
    (hkey : ∀ g x, x ∈ X → key (act g x) = key x)
    (rep : Fin m → α) (sz : Fin m → ℕ)
    (hrep_mem : ∀ i : Fin m, rep i ∈ X)
    (hkeys_nd : ((List.finRange m).map fun i => key (rep i)).Nodup)
    (hstab : ∀ i : Fin m, sz i * ((Finset.univ : Finset (Fin 48)).filter fun g => act g (rep i) = rep i).card = 48)
    (hsz : ((List.finRange m).map sz).sum = X.card) :
    (∀ f : α → ℝ, (∀ g x, x ∈ X → f (act g x) = f x) →
      ∑ x ∈ X, f x = ∑ i : Fin m, (sz i : ℝ) * f (rep i)) ∧
    (∀ x ∈ X, ∃ i : Fin m, ∃ g : Fin 48, act g x = rep i) := by
  let orbs : List (α × ℕ) := (List.finRange m).map fun i => (rep i, sz i)
  have hb := orbit_both X act hone hmul hmem key hkey orbs
    (fun e he => by rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact hrep_mem i)
    (by dsimp only [orbs]; rw [List.map_map]; exact hkeys_nd)
    (fun e he => by rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi]; exact hstab i)
    (by dsimp only [orbs]; rw [List.map_map]; exact hsz)
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · rw [hb.1 f hf]; dsimp only [orbs]; rw [List.map_map]
    exact list_sum_finRange_eq m (fun i => (sz i : ℝ) * f (rep i))
  · obtain ⟨e, he, g, hg⟩ := hb.2 x hx
    rcases List.mem_map.mp he with ⟨i, _, hi⟩; rw [← hi] at hg; exact ⟨i, g, hg⟩

private lemma p_orbit_spec_gen (X : Finset (Finset Mode × Finset Mode))
    (hX : ∀ x, x ∈ X ↔ x.1 ∈ Rsector 0 ∧ x.2 ∈ Rsector 1)
    (hcard : X.card = 2940) :
    (∀ f : Finset Mode × Finset Mode → ℝ,
      (∀ g x, x ∈ X → f (actS g x.1, actS g x.2) = f x) →
      ∑ x ∈ X, f x = ∑ i : Fin 87, (FastM.pSzM i.val : ℝ) * f (pRep i)) ∧
    (∀ x ∈ X, ∃ i : Fin 87, ∃ g : Fin 48, actS g x.1 = (pRep i).1 ∧ actS g x.2 = (pRep i).2) := by
  have hc := t_checkPOrbs; unfold FastM.checkPOrbs at hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  have hb := orbit_both_fin 87 X (fun g x => (actS g x.1, actS g x.2))
    (fun x => Prod.ext (actS_one x.1) (actS_one x.2))
    (fun g h x => Prod.ext (actS_mul g h x.1) (actS_mul g h x.2))
    (fun g x hx => (hX _).mpr ⟨actS_mem_Rsector g ((hX x).mp hx).1, actS_mem_Rsector g ((hX x).mp hx).2⟩)
    pKey
    (fun g x hx => pKey_ohInvariant g ((hX x).mp hx).1 ((hX x).mp hx).2)
    pRep (fun i => FastM.pSzM i.val)
    (fun i => (hX _).mpr ⟨p_rep_mem1 i, p_rep_mem2 i⟩)
    p_keys_nd
    (fun i => by
      have hs := p_stab i; convert hs using 2
      exact congrArg Finset.card (by ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Prod.ext_iff))
    (by rw [hcard, ← hc.1.2, foldl_sum_rangeM_eq]; exact list_sum_finRange_eq 87 (fun i => FastM.pSzM i.val))
  exact ⟨hb.1, fun x hx => let ⟨i, g, hg⟩ := hb.2 x hx; ⟨i, g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩⟩

lemma p_orbit_spec :
    (∀ f : Finset Mode × Finset Mode → ℝ,
      (∀ g x, x ∈ Rsector 0 ×ˢ Rsector 1 → f (actS g x.1, actS g x.2) = f x) →
      ∑ x ∈ Rsector 0 ×ˢ Rsector 1, f x = ∑ i : Fin 87, (FastM.pSzM i.val : ℝ) * f (pRep i)) ∧
    (∀ x ∈ Rsector 0 ×ˢ Rsector 1, ∃ i : Fin 87, ∃ g : Fin 48, actS g x.1 = (pRep i).1 ∧ actS g x.2 = (pRep i).2) :=
  p_orbit_spec_gen (Rsector 0 ×ˢ Rsector 1) (fun _ => Finset.mem_product) (by rw [Finset.card_product, Rsector0_card, Rsector1_card])

-- 6. Kinetic energy membership & matching
lemma s1Rep_kinetic (i : Fin 7) :
    kineticEnergy (s1Rep i) = (let (p, q) := FastM.s1GetM i.val; FastM.kineticM (FastM.mkS1M p q) : ℤ) := by
  rcases h : FastM.s1GetM i.val with ⟨p, q⟩
  have hm := s1GetM_mem i; simp only [h] at hm
  have hsp := mkS1M_spec hm.1 hm.2
  have hlen : (FastM.mkS1M p q).length = 7 := by
    have hc := (mkS1_mem_S1 hm.1 hm.2)
    simp only [S1set, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [← hsp.1, card_modeOfList (list_nodup_of_lt hsp.2.1) hsp.2.2] at hc; exact hc.1
  simp only [s1Rep, h, ← hsp.1]; exact (kineticM_modeOfList (list_nodup_of_lt hsp.2.1) hsp.2.2 hlen).symm

lemma s2Rep_kinetic (i : Fin 114) :
    kineticEnergy (s2Rep i) = (let (p1, p2, q1, q2) := FastM.s2GetM i.val; FastM.kineticM (FastM.mkS2M p1 p2 q1 q2) : ℤ) := by
  rcases h : FastM.s2GetM i.val with ⟨p1, p2, q1, q2⟩
  have hm := s2GetM_mem i; simp only [h] at hm
  have hsp := mkS2M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.2.1 hm.2.2.2.2.2 (Nat.ne_of_lt hm.2.2.2.1)
  have hlen : (FastM.mkS2M p1 p2 q1 q2).length = 7 := by
    have hc := mkS2_mem_S2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
    simp only [S2set, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [← hsp.1, card_modeOfList (list_nodup_of_lt hsp.2.1) hsp.2.2] at hc; exact hc.1
  simp only [s2Rep, h, ← hsp.1]; exact (kineticM_modeOfList (list_nodup_of_lt hsp.2.1) hsp.2.2 hlen).symm

lemma s1_kinetic_mem {s : Finset Mode} (hs : s ∈ S1set) :
    kineticEnergy s = 2 ∨ kineticEnergy s = 4 ∨ kineticEnergy s = 6 ∨ kineticEnergy s = 8 := by
  obtain ⟨i, g, hg⟩ := s1_orbit_spec.2 s hs
  rw [← ohAct_kinetic g s, hg, s1Rep_kinetic]
  have hc := t_checkKineticS1S2; unfold FastM.checkKineticS1S2 at hc; simp only [Bool.and_eq_true] at hc
  have hi := all_rangeM hc.1 i.isLt
  rcases h : FastM.s1GetM i.val with ⟨p, q⟩
  simp only [h, listMem_iff, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h2 | h4 | h6 | h8 <;> simp_all

lemma s2_kinetic_mem {s : Finset Mode} (hs : s ∈ S2set) :
    kineticEnergy s ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] : List ℤ) := by
  obtain ⟨i, g, hg⟩ := s2_orbit_spec.2 s hs
  rw [← ohAct_kinetic g s, hg, s2Rep_kinetic]
  have hc := t_checkKineticS1S2; unfold FastM.checkKineticS1S2 at hc; simp only [Bool.and_eq_true] at hc
  have hi := all_rangeM hc.2 i.isLt
  rcases h : FastM.s2GetM i.val with ⟨p1, p2, q1, q2⟩
  simp only [h, listMem_iff] at hi
  change (FastM.kineticM (FastM.mkS2M p1 p2 q1 q2) : ℤ) ∈ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
  omega

-- 7. Multi-orbit equivariant constructors (`multiTab`, `v2Fun`, `u0Fun`, `pFun`, `wFun`, `rhoTabFun`)
lemma evalEquiv_sum {ι : Type*} (t : Finset ι) (tabs : ι → Finset Mode → ℝ) (S : Finset Mode) :
    evalEquiv (fun X => ∑ i ∈ t, tabs i X) S = ∑ i ∈ t, evalEquiv (tabs i) S := by
  unfold evalEquiv; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_div]

lemma evalEquiv2_sum {ι : Type*} (t : Finset ι) (tabs : ι → Finset Mode × Finset Mode → ℝ)
    (p : Finset Mode × Finset Mode) :
    evalEquiv2 (fun X => ∑ i ∈ t, tabs i X) p = ∑ i ∈ t, evalEquiv2 (tabs i) p := by
  unfold evalEquiv2; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_div]

noncomputable def multiTab {m : ℕ} (rep : Fin m → Finset Mode) (sz : Fin m → ℕ) (val : Fin m → ℝ)
    (S : Finset Mode) : ℝ :=
  ∑ i : Fin m, singleTab (rep i) (sz i) (val i) S

noncomputable def multiTab2 {m : ℕ} (rep : Fin m → Finset Mode × Finset Mode) (sz : Fin m → ℕ) (val : Fin m → ℝ)
    (p : Finset Mode × Finset Mode) : ℝ :=
  ∑ i : Fin m, singleTab2 (rep i) (sz i) (val i) p

lemma evalEquiv_multiTab_of_rep {m : ℕ} (rep : Fin m → Finset Mode) (sz : Fin m → ℕ) (val : Fin m → ℝ)
    (hkey_inv : ∀ g (i : Fin m), stateKey (actS g (rep i)) = stateKey (rep i))
    (hnd : ((List.finRange m).map fun i => stateKey (rep i)).Nodup)
    (hstab : ∀ i : Fin m, sz i * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g (rep i) = rep i).card = 48)
    (hsgn : ∀ i : Fin m, val i ≠ 0 → ∀ g : Fin 48, actS g (rep i) = rep i → chi g * permSign g (rep i) = 1)
    {S : Finset Mode} {i0 : Fin m} {g0 : Fin 48} (hg0 : actS g0 S = rep i0) :
    evalEquiv (multiTab rep sz val) S = chi g0 * permSign g0 S * val i0 := by
  unfold multiTab; rw [evalEquiv_sum]
  rw [Finset.sum_eq_single i0]
  · exact evalEquiv_single_of_rep (rep i0) (sz i0) (val i0) (hstab i0) (hsgn i0) hg0
  · intro i _ hne
    apply evalEquiv_single_zero
    intro g he
    have hk : stateKey (rep i0) = stateKey (rep i) := by
      have h1 : actS (ohMul g (ohInv g0)) (rep i0) = rep i := by
        rw [actS_mul, ← hg0, actS_inv_left]; exact he
      rw [← h1, hkey_inv]
    have hinj : Function.Injective (fun j : Fin m => stateKey (rep j)) := by
      intro a b hab
      have h := List.nodup_iff_injective_get.mp hnd
      have ha : ((List.finRange m).map fun j => stateKey (rep j)).get ⟨a.val, by simp⟩ = stateKey (rep a) := by simp
      have hb : ((List.finRange m).map fun j => stateKey (rep j)).get ⟨b.val, by simp⟩ = stateKey (rep b) := by simp
      have := h (ha.trans (hab.trans hb.symm))
      exact Fin.ext (by simpa using congrArg Fin.val this)
    exact hne (hinj hk.symm)
  · intro h; exact absurd (Finset.mem_univ i0) h

lemma evalEquiv2_multiTab_of_rep {m : ℕ} (rep : Fin m → Finset Mode × Finset Mode) (sz : Fin m → ℕ) (val : Fin m → ℝ)
    (hkey_inv : ∀ g (p0 p1 : Finset Mode), p0 ∈ Rsector 0 → p1 ∈ Rsector 1 → pKey (actS g p0, actS g p1) = pKey (p0, p1))
    (hmem : ∀ i : Fin m, (rep i).1 ∈ Rsector 0 ∧ (rep i).2 ∈ Rsector 1)
    (hnd : ((List.finRange m).map fun i => pKey (rep i)).Nodup)
    (hstab : ∀ i : Fin m, sz i * ((Finset.univ : Finset (Fin 48)).filter fun g => actS g (rep i).1 = (rep i).1 ∧ actS g (rep i).2 = (rep i).2).card = 48)
    (hsgn : ∀ i : Fin m, val i ≠ 0 → ∀ g : Fin 48, actS g (rep i).1 = (rep i).1 → actS g (rep i).2 = (rep i).2 → permSign g (rep i).1 * permSign g (rep i).2 = 1)
    {p0 p1 : Finset Mode} {i0 : Fin m} {g0 : Fin 48}
    (h0 : actS g0 p0 = (rep i0).1) (h1 : actS g0 p1 = (rep i0).2) :
    evalEquiv2 (multiTab2 rep sz val) (p0, p1) = permSign g0 p0 * permSign g0 p1 * val i0 := by
  unfold multiTab2; rw [evalEquiv2_sum]
  rw [Finset.sum_eq_single i0]
  · exact evalEquiv2_single_of_rep (rep i0).1 (rep i0).2 (sz i0) (val i0) (hstab i0) (hsgn i0) h0 h1
  · intro i _ hne
    apply evalEquiv2_single_zero
    intro g ⟨ha, hb⟩
    have hk : pKey (rep i0) = pKey (rep i) := by
      have ha' : actS (ohMul g (ohInv g0)) (rep i0).1 = (rep i).1 := by rw [actS_mul, ← h0, actS_inv_left]; exact ha
      have hb' : actS (ohMul g (ohInv g0)) (rep i0).2 = (rep i).2 := by rw [actS_mul, ← h1, actS_inv_left]; exact hb
      have := hkey_inv (ohMul g (ohInv g0)) (rep i0).1 (rep i0).2 (hmem i0).1 (hmem i0).2
      rw [ha', hb'] at this; exact this.symm
    have hinj : Function.Injective (fun j : Fin m => pKey (rep j)) := by
      intro a b hab
      have h := List.nodup_iff_injective_get.mp hnd
      have ha1 : ((List.finRange m).map fun j => pKey (rep j)).get ⟨a.val, by simp⟩ = pKey (rep a) := by simp
      have hb1 : ((List.finRange m).map fun j => pKey (rep j)).get ⟨b.val, by simp⟩ = pKey (rep b) := by simp
      have := h (ha1.trans (hab.trans hb1.symm))
      exact Fin.ext (by simpa using congrArg Fin.val this)
    exact hne (hinj hk.symm)
  · intro h; exact absurd (Finset.mem_univ i0) h

-- Stabilizer sign helpers from `FastM`
lemma stabSignS_sound {s H P : List ℕ} {val : ℤ}
    (hspec : modeOfList s = (fermiSea \ modeOfList H) ∪ modeOfList P)
    (hs_s : s.Pairwise (· < ·)) (hlt_s : ∀ x ∈ s, x < 27)
    (hsH : H.Pairwise (· < ·)) (hsP : P.Pairwise (· < ·))
    (hH : ∀ x ∈ H, x ∈ s0Nats) (hP : ∀ x ∈ P, x ∈ outNats)
    (hchk : FastM.stabSignS s H P val = true) :
    (val : ℝ) ≠ 0 → ∀ g : Fin 48, actS g (modeOfList s) = modeOfList s →
      chi g * permSign g (modeOfList s) = 1 := by
  intro hv g hg
  have hvz : val ≠ 0 := by exact_mod_cast hv
  have hbeq : FastM.intBeq val 0 = false := by cases h : FastM.intBeq val 0 <;> [rfl; exact absurd (intBeq_eq_true h) hvz]
  unfold FastM.stabSignS at hchk; rw [hbeq] at hchk
  have hgchk := all_rangeM hchk g.isLt
  have hm := mk_HP_mem hH hP; have hsd := sdiff_mk_HP (modeOfList H) (modeOfList P) hm.1 hm.2
  rw [hspec, actS_eq_iff_HP, hsd.1, hsd.2,
      actS_modeOfList_eq_iff g hsH hsH (fun x hx => s0Nats_lt_all x (hH x hx)) (fun x hx => s0Nats_lt_all x (hH x hx)),
      actS_modeOfList_eq_iff g hsP hsP (fun x hx => outNats_lt_all x (hP x hx)) (fun x hx => outNats_lt_all x (hP x hx))] at hg
  have hcond : (FastM.listBeq (FastM.insertSort (H.map (FastM.ohNatM g.val))) H &&
      FastM.listBeq (FastM.insertSort (P.map (FastM.ohNatM g.val))) P) = true := by
    simp only [Bool.and_eq_true, listBeq_iff]; exact hg
  rw [hcond] at hgchk
  have h1 := intBeq_eq_true hgchk
  rw [chi_eq_chiM, permSign_eq_permSignM g hs_s hlt_s]; exact_mod_cast h1

lemma stabSignP_sound {p0 p1 p2 q : ℕ} {val : ℤ}
    (hp0 : p0 ∈ s0Nats) (hlt : p1 < p2) (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hq : q ∈ outNats)
    (hchk : FastM.stabSignP p0 [p1, p2] q val = true) :
    (val : ℝ) ≠ 0 → ∀ g : Fin 48, actS g (mkR0 p0) = mkR0 p0 → actS g (mkR1 p1 p2 q) = mkR1 p1 p2 q →
      permSign g (mkR0 p0) * permSign g (mkR1 p1 p2 q) = 1 := by
  intro hv g h0 h1
  have hvz : val ≠ 0 := by exact_mod_cast hv
  have hbeq : FastM.intBeq val 0 = false := by cases h : FastM.intBeq val 0 <;> [rfl; exact absurd (intBeq_eq_true h) hvz]
  unfold FastM.stabSignP at hchk; rw [hbeq] at hchk
  have hgchk := all_rangeM hchk g.isLt
  have hm0 := mk_HP_mem (H := [p0]) (P := []) (by simp [hp0]) (by simp)
  have hs0 := sdiff_mk_HP (modeOfList [p0]) (modeOfList []) hm0.1 hm0.2
  rw [← mkR0_eq_union] at hs0
  have hm1 := mk_HP_mem (H := [p1, p2]) (P := [q])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by simp [hq])
  have hs1 := sdiff_mk_HP (modeOfList [p1, p2]) (modeOfList [q]) hm1.1 hm1.2
  rw [← mkR1_eq_union] at hs1
  rw [actS_eq_iff_HP, hs0.1, hs0.2,
      actS_modeOfList_eq_iff g (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
        (by simp [s0Nats_lt_all p0 hp0]) (by simp [s0Nats_lt_all p0 hp0])] at h0
  rw [actS_eq_iff_HP, hs1.1, hs1.2,
      actS_modeOfList_eq_iff g (by simp [hlt]) (by simp [hlt])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact s0Nats_lt_all _ (by assumption))
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact s0Nats_lt_all _ (by assumption)),
      actS_modeOfList_eq_iff g (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
        (by simp [outNats_lt_all q hq]) (by simp [outNats_lt_all q hq])] at h1
  have hcond : (Nat.beq (FastM.ohNatM g.val p0) p0 &&
      FastM.listBeq (FastM.insertSort ([p1, p2].map (FastM.ohNatM g.val))) [p1, p2] &&
      Nat.beq (FastM.ohNatM g.val q) q) = true := by
    simp only [Bool.and_eq_true, Nat.beq_eq, listBeq_iff]
    exact ⟨⟨by simpa [FastM.insertSort, FastM.insertNat] using h0.1, h1.1⟩,
            by simpa [FastM.insertSort, FastM.insertNat] using h1.2⟩
  dsimp only [List.headD, List.getD] at hgchk; rw [hcond] at hgchk
  have hsp0 := mkR0M_spec hp0
  have hsp1 := mkR1M_spec hp1 hp2 (Nat.ne_of_lt hlt) hq
  rw [← hsp0.1, ← hsp1.1, permSign_eq_permSignM g hsp0.2.1 hsp0.2.2, permSign_eq_permSignM g hsp1.2.1 hsp1.2.2]
  exact_mod_cast intBeq_eq_true hgchk

-- Define `v2Fun`, `u0Fun`, `pFun`, `wFun`, `rhoTabFun`
noncomputable def tabV2S1 : Finset Mode → ℝ := multiTab s1Rep (fun i => FastM.s1SzM i.val) (fun i => (FastM.v2S1M i.val : ℝ))
noncomputable def tabV2S2 : Finset Mode → ℝ := multiTab s2Rep (fun i => FastM.s2SzM i.val) (fun i => (FastM.v2S2M i.val : ℝ))
noncomputable def v2Fun (S : Finset Mode) : ℝ :=
  if S = fermiSea then (FastM.v2S0M : ℝ) else evalEquiv tabV2S1 S + evalEquiv tabV2S2 S

noncomputable def tabU0 : Finset Mode → ℝ := multiTab t2Rep (fun i => FastM.t2SzM i.val) (fun i => ((FastM.t2GetM i.val).2.2.2 : ℝ))
noncomputable def u0Fun (T : Finset Mode) : ℝ := evalEquiv tabU0 T

noncomputable def tabP : Finset Mode × Finset Mode → ℝ := multiTab2 pRep (fun i => FastM.pSzM i.val) (fun i => ((FastM.pGetM i.val).2.2.2.2 : ℝ))
noncomputable def pFun (p : Finset Mode × Finset Mode) : ℝ := evalEquiv2 tabP p

noncomputable def wFun (r : Finset Mode) : ℝ :=
  (∑ g : Fin 48, ∑ i : Fin 16, if actS g r = r1Rep i then (FastM.r1SzM i.val : ℝ) * ((FastM.r1GetM i.val).2.2.2 : ℝ) else 0) / 48

noncomputable def rhoTabFun (r : Finset Mode) (i : Fin 7) : ℝ :=
  (∑ g : Fin 48, chi g * permSign g r *
    ∑ idx : Fin 16, if actS g r = r1Rep idx then (FastM.r1SzM idx.val : ℝ) * (FastM.rhoGetM idx.val (permS0 g i).val : ℝ) else 0) / 48

lemma v2Fun_equiv (g : Fin 48) (S : Finset Mode) :
    v2Fun (actS g S) = chi g * permSign g S * v2Fun S := by
  unfold v2Fun
  have heq_f : actS g S = fermiSea ↔ S = fermiSea := by
    constructor
    · intro h; have := congrArg (actS (ohInv g)) h; rwa [actS_inv_left, actS_fermiSea] at this
    · rintro rfl; exact actS_fermiSea g
  by_cases hS : S = fermiSea
  · subst hS; rw [ite_eq_left (heq_f.mpr rfl), ite_eq_left rfl]
    change (FastM.v2S0M : ℝ) = chi g * chi g * (FastM.v2S0M : ℝ)
    rw [← sq, chi_sq, one_mul]
  · rw [ite_eq_right (fun h => hS (heq_f.mp h)), ite_eq_right hS,
        evalEquiv_equivariant, evalEquiv_equivariant]; ring

lemma u0Fun_equiv (g : Fin 48) (T : Finset Mode) :
    u0Fun (actS g T) = chi g * permSign g T * u0Fun T :=
  evalEquiv_equivariant tabU0 g T

lemma pFun_equiv (g : Fin 48) (r0 r1 : Finset Mode) :
    pFun (actS g r0, actS g r1) = permSign g r0 * permSign g r1 * pFun (r0, r1) :=
  evalEquiv2_equivariant tabP g r0 r1

lemma wFun_inv (g : Fin 48) (r : Finset Mode) : wFun (actS g r) = wFun r := by
  unfold wFun; congr 1
  have hcomp := Equiv.sum_comp (ohMulRightEquiv g) (fun h =>
    ∑ i : Fin 16, if actS h r = r1Rep i then (FastM.r1SzM i.val : ℝ) * ((FastM.r1GetM i.val).2.2.2 : ℝ) else 0)
  rw [← hcomp]; apply Finset.sum_congr rfl; intro h _
  dsimp [ohMulRightEquiv]; simp_rw [actS_mul]

lemma permS0_mul (g h : Fin 48) (i : Fin 7) : permS0 (ohMul g h) i = permS0 g (permS0 h i) := by
  apply s0Mode_inj; simp only [s0Mode_permS0, ohAct_mul]

lemma rhoTabFun_equiv (h : Fin 48) (r : Finset Mode) (i : Fin 7) :
    rhoTabFun (actS h r) (permS0 h i) = chi h * permSign h r * rhoTabFun r i := by
  unfold rhoTabFun
  have hrew : ∑ g : Fin 48, chi g * permSign g (actS h r) *
      ∑ idx : Fin 16, (if actS g (actS h r) = r1Rep idx then (FastM.r1SzM idx.val : ℝ) * (FastM.rhoGetM idx.val (permS0 g (permS0 h i)).val : ℝ) else 0) =
      chi h * permSign h r * ∑ g : Fin 48, chi g * permSign g r *
      ∑ idx : Fin 16, (if actS g r = r1Rep idx then (FastM.r1SzM idx.val : ℝ) * (FastM.rhoGetM idx.val (permS0 g i).val : ℝ) else 0) := by
    have hcomp := Equiv.sum_comp (ohMulRightEquiv h) (fun g => chi g * permSign g r *
      ∑ idx : Fin 16, (if actS g r = r1Rep idx then (FastM.r1SzM idx.val : ℝ) * (FastM.rhoGetM idx.val (permS0 g i).val : ℝ) else 0))
    rw [← hcomp, Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _
    dsimp [ohMulRightEquiv]; simp_rw [chi_mul, permSign_mul, actS_mul, permS0_mul]
    have hc := chi_sq h; have hp := permSign_sq h r
    set S := ∑ idx : Fin 16, if actS g (actS h r) = r1Rep idx then (FastM.r1SzM idx.val : ℝ) * (FastM.rhoGetM idx.val (permS0 g (permS0 h i)).val : ℝ) else 0
    symm
    calc chi h * permSign h r * (chi g * chi h * (permSign g (actS h r) * permSign h r) * S)
        = (chi h ^ 2) * (permSign h r ^ 2) * (chi g * permSign g (actS h r) * S) := by ring
      _ = chi g * permSign g (actS h r) * S := by rw [hc, hp]; ring
  rw [hrew]; ring

lemma v2Fun_of_s1 {S : Finset Mode} {idx : Fin 7} {g0 : Fin 48} (hS : S ∈ S1set) (hg0 : actS g0 S = s1Rep idx) :
    v2Fun S = chi g0 * permSign g0 S * (FastM.v2S1M idx.val : ℝ) := by
  unfold v2Fun
  have hne : S ≠ fermiSea := fun h => by
    subst h; simp only [S1set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.sdiff_self, Finset.card_empty] at hS; omega
  rw [ite_eq_right hne]
  have hz : evalEquiv tabV2S2 S = 0 := by
    unfold tabV2S2 multiTab; rw [evalEquiv_sum]; apply Finset.sum_eq_zero; intro j _
    apply evalEquiv_single_zero; intro g he
    have hm1 := actS_mem_S1set g hS; rw [he] at hm1
    have hm2 := s2_rep_mem j
    simp only [S1set, S2set, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2; omega
  rw [hz, add_zero]
  exact evalEquiv_multiTab_of_rep s1Rep (fun i => FastM.s1SzM i.val) (fun i => (FastM.v2S1M i.val : ℝ))
    (fun g i => by have hm := s1_rep_mem i; simp only [S1set, Finset.mem_filter, Finset.mem_univ, true_and] at hm
                   exact stateKey_ohInvariant g (by have := card_sdiff_fermiSea_of_cards hm.1 hm.2; omega) (by omega))
    s1_keys_nd s1_stab
    (fun i => by
      rcases h : FastM.s1GetM i.val with ⟨p, q⟩
      have hm := s1GetM_mem i; simp only [h] at hm
      have hsp := mkS1M_spec hm.1 hm.2
      have hchk := all_rangeM t_checkStabV2S1 i.isLt; simp only [h] at hchk
      simp only [s1Rep, h, ← hsp.1]
      exact stabSignS_sound (by rw [hsp.1, mkS1_eq_union]) hsp.2.1 hsp.2.2 (List.pairwise_singleton _ _)
        (List.pairwise_singleton _ _) (by simp [hm.1]) (by simp [hm.2]) hchk)
    hg0

lemma v2Fun_of_s2 {S : Finset Mode} {idx : Fin 114} {g0 : Fin 48} (hS : S ∈ S2set) (hg0 : actS g0 S = s2Rep idx) :
    v2Fun S = chi g0 * permSign g0 S * (FastM.v2S2M idx.val : ℝ) := by
  unfold v2Fun
  have hne : S ≠ fermiSea := fun h => by
    subst h; simp only [S2set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.sdiff_self, Finset.card_empty] at hS; omega
  rw [ite_eq_right hne]
  have hz : evalEquiv tabV2S1 S = 0 := by
    unfold tabV2S1 multiTab; rw [evalEquiv_sum]; apply Finset.sum_eq_zero; intro j _
    apply evalEquiv_single_zero; intro g he
    have hm1 := actS_mem_S2set g hS; rw [he] at hm1
    have hm2 := s1_rep_mem j
    simp only [S1set, S2set, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2; omega
  rw [hz, zero_add]
  exact evalEquiv_multiTab_of_rep s2Rep (fun i => FastM.s2SzM i.val) (fun i => (FastM.v2S2M i.val : ℝ))
    (fun g i => by have hm := s2_rep_mem i; simp only [S2set, Finset.mem_filter, Finset.mem_univ, true_and] at hm
                   exact stateKey_ohInvariant g (by have := card_sdiff_fermiSea_of_cards hm.1 hm.2; omega) (by omega))
    s2_keys_nd s2_stab
    (fun i => by
      rcases h : FastM.s2GetM i.val with ⟨p1, p2, q1, q2⟩
      have hm := s2GetM_mem i; simp only [h] at hm
      have hsp := mkS2M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.2.1 hm.2.2.2.2.2 (Nat.ne_of_lt hm.2.2.2.1)
      have hchk := all_rangeM t_checkStabV2S2 i.isLt; simp only [h] at hchk
      simp only [s2Rep, h, ← hsp.1]
      exact stabSignS_sound (by rw [hsp.1, mkS2_eq_union]) hsp.2.1 hsp.2.2 (by simp [hm.1]) (by simp [hm.2.2.2.1])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.1; exact hm.2.2.1])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.2.2.2.1; exact hm.2.2.2.2.2]) hchk)
    hg0

lemma u0Fun_of_t2 {T : Finset Mode} {idx : Fin 44} {g0 : Fin 48} (hg0 : actS g0 T = t2Rep idx) :
    u0Fun T = chi g0 * permSign g0 T * ((FastM.t2GetM idx.val).2.2.2 : ℝ) :=
  evalEquiv_multiTab_of_rep t2Rep (fun i => FastM.t2SzM i.val) (fun i => ((FastM.t2GetM i.val).2.2.2 : ℝ))
    (fun g i => by have hm := t2_rep_mem i; simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and] at hm
                   exact stateKey_ohInvariant g (by have := card_sdiff_fermiSea_of_cards hm.1 hm.2; omega) (by omega))
    t2_keys_nd t2_stab
    (fun i => by
      rcases h : FastM.t2GetM i.val with ⟨p, q1, q2, u⟩
      have hm := t2GetM_mem i; simp only [h] at hm
      have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
      have hchk := all_rangeM t_checkStabU0T2 i.isLt; simp only [h] at hchk
      simp only [t2Rep, h, ← hsp.1]
      exact stabSignS_sound (by rw [hsp.1, mkT2_eq_union]) hsp.2.1 hsp.2.2 (List.pairwise_singleton _ _)
        (by simp [hm.2.1]) (by simp [hm.1])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.2.1; exact hm.2.2.2]) hchk)
    hg0

lemma pFun_of_p {r0 r1 : Finset Mode} {idx : Fin 87} {g0 : Fin 48}
    (h0 : actS g0 r0 = (pRep idx).1) (h1 : actS g0 r1 = (pRep idx).2) :
    pFun (r0, r1) = permSign g0 r0 * permSign g0 r1 * ((FastM.pGetM idx.val).2.2.2.2 : ℝ) :=
  evalEquiv2_multiTab_of_rep pRep (fun i => FastM.pSzM i.val) (fun i => ((FastM.pGetM i.val).2.2.2.2 : ℝ))
    (fun g a b ha hb => pKey_ohInvariant g ha hb)
    (fun i => ⟨p_rep_mem1 i, p_rep_mem2 i⟩) p_keys_nd p_stab
    (fun i => by
      rcases h : FastM.pGetM i.val with ⟨p0, p1, p2, q, v⟩
      have hm := pGetM_mem i; simp only [h] at hm
      have hchk := all_rangeM t_checkStabP i.isLt; simp only [h] at hchk
      simp only [pRep, h]
      exact stabSignP_sound hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 hchk)
    h0 h1

lemma wFun_of_r1 {r : Finset Mode} {idx : Fin 16} {g0 : Fin 48} (hg0 : actS g0 r = r1Rep idx) :
    wFun r = ((FastM.r1GetM idx.val).2.2.2 : ℝ) := by
  rw [← wFun_inv g0 r, hg0]; unfold wFun
  have hterm : ∀ g : Fin 48,
      (∑ i : Fin 16, if actS g (r1Rep idx) = r1Rep i then (FastM.r1SzM i.val : ℝ) * ((FastM.r1GetM i.val).2.2.2 : ℝ) else 0) =
      if actS g (r1Rep idx) = r1Rep idx then (FastM.r1SzM idx.val : ℝ) * ((FastM.r1GetM idx.val).2.2.2 : ℝ) else 0 := by
    intro g; rw [Finset.sum_eq_single idx]
    · intro i _ hne; apply ite_eq_right; intro he
      have hk : stateKey (r1Rep idx) = stateKey (r1Rep i) := by
        have hm := r1_rep_mem idx; simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rw [← he]; exact (stateKey_ohInvariant g (by have := card_sdiff_fermiSea_of_cards hm.1 hm.2; omega) (by omega)).symm
      have hinj : Function.Injective (fun j : Fin 16 => stateKey (r1Rep j)) := fun a b hab => by
        have h := List.nodup_iff_injective_get.mp r1_keys_nd
        have ha1 : ((List.finRange 16).map fun j => stateKey (r1Rep j)).get ⟨a.val, by simp⟩ = stateKey (r1Rep a) := by simp
        have hb1 : ((List.finRange 16).map fun j => stateKey (r1Rep j)).get ⟨b.val, by simp⟩ = stateKey (r1Rep b) := by simp
        have := h (ha1.trans (hab.trans hb1.symm))
        exact Fin.ext (by simpa using congrArg Fin.val this)
      exact hne (hinj hk.symm)
    · intro h; exact absurd (Finset.mem_univ idx) h
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have h48 : (((Finset.univ : Finset (Fin 48)).filter fun g => actS g (r1Rep idx) = r1Rep idx).card : ℝ) * (FastM.r1SzM idx.val : ℝ) = 48 := by
    have := r1_stab idx; rw [mul_comm] at this; exact_mod_cast this
  set wv : ℝ := ((FastM.r1GetM idx.val).2.2.2 : ℝ)
  set cnt : ℝ := (((Finset.univ : Finset (Fin 48)).filter fun g => actS g (r1Rep idx) = r1Rep idx).card : ℝ)
  change cnt * ((FastM.r1SzM idx.val : ℝ) * wv) / 48 = wv
  calc cnt * ((FastM.r1SzM idx.val : ℝ) * wv) / 48
      = (cnt * (FastM.r1SzM idx.val : ℝ)) * wv / 48 := by ring
    _ = wv := by rw [h48]; ring

lemma wFun_ge_one {r : Finset Mode} (hr : r ∈ Rsector 1) : 1 ≤ wFun r := by
  obtain ⟨idx, g0, hg0⟩ := r1_orbit_spec.2 r hr
  rw [wFun_of_r1 hg0]
  rcases h : FastM.r1GetM idx.val with ⟨p1, p2, q, w⟩
  have hm := r1GetM_mem idx; simp only [h] at hm ⊢
  exact_mod_cast hm.2.2.2.2

lemma rhoTabFun_of_r1 (idx : Fin 16) (i : Fin 7) :
    rhoTabFun (r1Rep idx) i = (FastM.rhoGetM idx.val i.val : ℝ) := by
  unfold rhoTabFun
  have hterm : ∀ g : Fin 48,
      chi g * permSign g (r1Rep idx) *
      (∑ j : Fin 16, if actS g (r1Rep idx) = r1Rep j then (FastM.r1SzM j.val : ℝ) * (FastM.rhoGetM j.val (permS0 g i).val : ℝ) else 0) =
      if actS g (r1Rep idx) = r1Rep idx then (FastM.r1SzM idx.val : ℝ) * (FastM.rhoGetM idx.val i.val : ℝ) else 0 := by
    intro g
    have hs : (∑ j : Fin 16, if actS g (r1Rep idx) = r1Rep j then (FastM.r1SzM j.val : ℝ) * (FastM.rhoGetM j.val (permS0 g i).val : ℝ) else 0) =
        if actS g (r1Rep idx) = r1Rep idx then (FastM.r1SzM idx.val : ℝ) * (FastM.rhoGetM idx.val (permS0 g i).val : ℝ) else 0 := by
      rw [Finset.sum_eq_single idx]
      · intro j _ hne; apply ite_eq_right; intro he
        have hk : stateKey (r1Rep idx) = stateKey (r1Rep j) := by
          have hm := r1_rep_mem idx; simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rw [← he]; exact (stateKey_ohInvariant g (by have := card_sdiff_fermiSea_of_cards hm.1 hm.2; omega) (by omega)).symm
        have hinj : Function.Injective (fun k : Fin 16 => stateKey (r1Rep k)) := fun a b hab => by
          have h := List.nodup_iff_injective_get.mp r1_keys_nd
          have ha1 : ((List.finRange 16).map fun k => stateKey (r1Rep k)).get ⟨a.val, by simp⟩ = stateKey (r1Rep a) := by simp
          have hb1 : ((List.finRange 16).map fun k => stateKey (r1Rep k)).get ⟨b.val, by simp⟩ = stateKey (r1Rep b) := by simp
          have := h (ha1.trans (hab.trans hb1.symm))
          exact Fin.ext (by simpa using congrArg Fin.val this)
        exact hne (hinj hk.symm)
      · intro h; exact absurd (Finset.mem_univ idx) h
    rw [hs]
    by_cases hg : actS g (r1Rep idx) = r1Rep idx
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hchk := all_rangeM (all_rangeM t_checkStabRho idx.isLt) g.isLt
      rcases h : FastM.r1GetM idx.val with ⟨p1, p2, q0, w⟩
      have hm := r1GetM_mem idx; simp only [h] at hm hchk
      have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
      have hst : actS g (mkR1 p1 p2 q0) = mkR1 p1 p2 q0 := by simpa [r1Rep, h] using hg
      have hm1 := mk_HP_mem (H := [p1, p2]) (P := [q0])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.1; exact hm.2.2.1]) (by simp [hm.2.2.2.1])
      have hsd := sdiff_mk_HP (modeOfList [p1, p2]) (modeOfList [q0]) hm1.1 hm1.2
      rw [← mkR1_eq_union] at hsd
      rw [actS_eq_iff_HP, hsd.1, hsd.2,
          actS_modeOfList_eq_iff g (by simp [hm.1]) (by simp [hm.1])
            (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact s0Nats_lt_all _ hm.2.1; exact s0Nats_lt_all _ hm.2.2.1])
            (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact s0Nats_lt_all _ hm.2.1; exact s0Nats_lt_all _ hm.2.2.1]),
          actS_modeOfList_eq_iff g (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
            (by simp [outNats_lt_all q0 hm.2.2.2.1]) (by simp [outNats_lt_all q0 hm.2.2.2.1])] at hst
      have hcond : (FastM.listBeq (FastM.insertSort ([p1, p2].map (FastM.ohNatM g.val))) [p1, p2] &&
          Nat.beq (FastM.ohNatM g.val q0) q0) = true := by
        simp only [Bool.and_eq_true, listBeq_iff, Nat.beq_eq]
        exact ⟨hst.1, by simpa [FastM.insertSort, FastM.insertNat] using hst.2⟩
      have hchk' := all_rangeM (all_rangeM t_checkStabRho idx.isLt) g.isLt
      have h_eq := h
      dsimp only [FastM.r1GetM] at h_eq
      rw [h_eq] at hchk
      dsimp only at hchk
      rw [hcond] at hchk; dsimp only at hchk
      have hi := intBeq_eq_true (all_rangeM hchk i.isLt)
      have hr : (FastM.rhoGetM idx.val (permS0 g i).val : ℝ) = chi g * permSign g (r1Rep idx) * (FastM.rhoGetM idx.val i.val : ℝ) := by
        change (FastM.rhoGetM idx.val (FastM.ohS0PosM g.val i.val) : ℝ) = _
        rw [chi_eq_chiM, show r1Rep idx = modeOfList (FastM.mkR1M p1 p2 q0) by rw [hsp.1]; simp [r1Rep, h],
            permSign_eq_permSignM g hsp.2.1 hsp.2.2]
        exact_mod_cast hi
      rw [hr]
      have hc := chi_sq g; have hp := permSign_sq g (r1Rep idx)
      ring_nf; rw [hc, hp]; ring
    · simp [hg]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have h48 : (((Finset.univ : Finset (Fin 48)).filter fun g => actS g (r1Rep idx) = r1Rep idx).card : ℝ) * (FastM.r1SzM idx.val : ℝ) = 48 := by
    have := r1_stab idx; rw [mul_comm] at this; exact_mod_cast this
  set rv : ℝ := (FastM.rhoGetM idx.val i.val : ℝ)
  set cnt : ℝ := (((Finset.univ : Finset (Fin 48)).filter fun g => actS g (r1Rep idx) = r1Rep idx).card : ℝ)
  change cnt * ((FastM.r1SzM idx.val : ℝ) * rv) / 48 = rv
  calc cnt * ((FastM.r1SzM idx.val : ℝ) * rv) / 48
      = (cnt * (FastM.r1SzM idx.val : ℝ)) * rv / 48 := by ring
    _ = rv := by rw [h48]; ring

-- 8. Action helpers connecting `actHPs1`/`actHPr1`/`actHPt2`/`actHPs2` to `actS`
lemma actS_mkS1 (g : Fin 48) {p q : ℕ} (hp : p ∈ s0Nats) (hq : q ∈ outNats) :
    let (a, b) := FastM.actHPs1 g.val p q; actS g (mkS1 p q) = mkS1 a b := by
  have hm := mk_HP_mem (H := [p]) (P := [q]) (by simp [hp]) (by simp [hq])
  have hsd := sdiff_mk_HP (modeOfList [p]) (modeOfList [q]) hm.1 hm.2
  rw [← mkS1_eq_union] at hsd
  dsimp only [FastM.actHPs1]
  have hap : FastM.ohNatM g.val p ∈ s0Nats :=
    (modeOfNat_mem_fermiSea_iff (ohNatM_lt g (s0Nats_lt_all p hp))).mp (by
      rw [← ohAct_modeOfNat g (s0Nats_lt_all p hp), ohAct_mem_fermiSea]
      exact (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p hp)).mpr hp)
  have hbq : FastM.ohNatM g.val q ∈ outNats :=
    (modeOfNat_not_mem_fermiSea_iff (ohNatM_lt g (outNats_lt_all q hq))).mp (by
      rw [← ohAct_modeOfNat g (outNats_lt_all q hq), ohAct_mem_fermiSea]
      exact (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q hq)).mpr hq)
  have hm2 := mk_HP_mem (H := [FastM.ohNatM g.val p]) (P := [FastM.ohNatM g.val q]) (by simp [hap]) (by simp [hbq])
  have hsd2 := sdiff_mk_HP (modeOfList [FastM.ohNatM g.val p]) (modeOfList [FastM.ohNatM g.val q]) hm2.1 hm2.2
  rw [← mkS1_eq_union] at hsd2
  rw [actS_eq_iff_HP, hsd.1, hsd.2, hsd2.1, hsd2.2]
  constructor
  · rw [actS_modeOfList_eq_iff g (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
      (by simp [s0Nats_lt_all p hp]) (by simp [s0Nats_lt_all _ hap])]; rfl
  · rw [actS_modeOfList_eq_iff g (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
      (by simp [outNats_lt_all q hq]) (by simp [outNats_lt_all _ hbq])]; rfl

lemma actS_pair_modeOfList (g : Fin 48) {a b : ℕ} (ha : a < 27) (hb : b < 27) :
    actS g (modeOfList [a, b]) = modeOfList [
      match Nat.ble (FastM.ohNatM g.val a) (FastM.ohNatM g.val b) with | true => FastM.ohNatM g.val a | false => FastM.ohNatM g.val b,
      match Nat.ble (FastM.ohNatM g.val a) (FastM.ohNatM g.val b) with | true => FastM.ohNatM g.val b | false => FastM.ohNatM g.val a] := by
  ext m; simp only [actS, modeOfList, Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  cases h : Nat.ble (FastM.ohNatM g.val a) (FastM.ohNatM g.val b) <;> simp only []
  · constructor
    · rintro ⟨_, ⟨x, rfl | rfl, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr rfl, (ohAct_modeOfNat g ha).symm⟩
      · exact ⟨_, Or.inl rfl, (ohAct_modeOfNat g hb).symm⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact ⟨modeOfNat b, ⟨b, Or.inr rfl, rfl⟩, ohAct_modeOfNat g hb⟩
      · exact ⟨modeOfNat a, ⟨a, Or.inl rfl, rfl⟩, ohAct_modeOfNat g ha⟩
  · constructor
    · rintro ⟨_, ⟨x, rfl | rfl, rfl⟩, rfl⟩
      · exact ⟨_, Or.inl rfl, (ohAct_modeOfNat g ha).symm⟩
      · exact ⟨_, Or.inr rfl, (ohAct_modeOfNat g hb).symm⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact ⟨modeOfNat a, ⟨a, Or.inl rfl, rfl⟩, ohAct_modeOfNat g ha⟩
      · exact ⟨modeOfNat b, ⟨b, Or.inr rfl, rfl⟩, ohAct_modeOfNat g hb⟩

lemma actS_mkR1 (g : Fin 48) {p1 p2 q : ℕ} (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hq : q ∈ outNats) :
    let (a, b, c) := FastM.actHPr1 g.val p1 p2 q; actS g (mkR1 p1 p2 q) = mkR1 a b c := by
  dsimp only [FastM.actHPr1]
  have ha : FastM.ohNatM g.val p1 ∈ s0Nats :=
    (modeOfNat_mem_fermiSea_iff (ohNatM_lt g (s0Nats_lt_all p1 hp1))).mp (by
      rw [← ohAct_modeOfNat g (s0Nats_lt_all p1 hp1), ohAct_mem_fermiSea]
      exact (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p1 hp1)).mpr hp1)
  have hb : FastM.ohNatM g.val p2 ∈ s0Nats :=
    (modeOfNat_mem_fermiSea_iff (ohNatM_lt g (s0Nats_lt_all p2 hp2))).mp (by
      rw [← ohAct_modeOfNat g (s0Nats_lt_all p2 hp2), ohAct_mem_fermiSea]
      exact (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p2 hp2)).mpr hp2)
  have hc : FastM.ohNatM g.val q ∈ outNats :=
    (modeOfNat_not_mem_fermiSea_iff (ohNatM_lt g (outNats_lt_all q hq))).mp (by
      rw [← ohAct_modeOfNat g (outNats_lt_all q hq), ohAct_mem_fermiSea]
      exact (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q hq)).mpr hq)
  rw [mkR1_eq_union, mkR1_eq_union, actS_eq_iff_HP]
  have hm1 := mk_HP_mem (H := [p1, p2]) (P := [q]) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by simp [hq])
  have hsd1 := sdiff_mk_HP (modeOfList [p1, p2]) (modeOfList [q]) hm1.1 hm1.2
  have hm2 : modeOfList [match Nat.ble (FastM.ohNatM g.val p1) (FastM.ohNatM g.val p2) with | true => FastM.ohNatM g.val p1 | false => FastM.ohNatM g.val p2,
                         match Nat.ble (FastM.ohNatM g.val p1) (FastM.ohNatM g.val p2) with | true => FastM.ohNatM g.val p2 | false => FastM.ohNatM g.val p1] ⊆ fermiSea ∧
             ∀ y ∈ modeOfList [FastM.ohNatM g.val q], y ∉ fermiSea :=
    mk_HP_mem (by intro x hx; cases hble : Nat.ble (FastM.ohNatM g.val p1) (FastM.ohNatM g.val p2) <;> simp only [hble, List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;> first | exact ha | exact hb) (by simp [hc])
  have hsd2 := sdiff_mk_HP _ _ hm2.1 hm2.2
  dsimp only at hsd1 hsd2
  rw [hsd1.1, hsd1.2]
  refine ⟨(actS_pair_modeOfList g (s0Nats_lt_all p1 hp1) (s0Nats_lt_all p2 hp2)).trans hsd2.1.symm, ?_⟩
  refine Eq.trans ?_ hsd2.2.symm
  rw [actS_modeOfList_eq_iff g (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
    (by simp [outNats_lt_all q hq]) (by simp [outNats_lt_all _ hc])]; rfl

lemma actS_mkT2 (g : Fin 48) {p q1 q2 : ℕ} (hp : p ∈ s0Nats) (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) :
    let (a, b, c) := FastM.actHPt2 g.val p q1 q2; actS g (mkT2 p q1 q2) = mkT2 a b c := by
  dsimp only [FastM.actHPt2]
  have ha : FastM.ohNatM g.val p ∈ s0Nats :=
    (modeOfNat_mem_fermiSea_iff (ohNatM_lt g (s0Nats_lt_all p hp))).mp (by
      rw [← ohAct_modeOfNat g (s0Nats_lt_all p hp), ohAct_mem_fermiSea]
      exact (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p hp)).mpr hp)
  have hb : FastM.ohNatM g.val q1 ∈ outNats :=
    (modeOfNat_not_mem_fermiSea_iff (ohNatM_lt g (outNats_lt_all q1 hq1))).mp (by
      rw [← ohAct_modeOfNat g (outNats_lt_all q1 hq1), ohAct_mem_fermiSea]
      exact (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q1 hq1)).mpr hq1)
  have hc : FastM.ohNatM g.val q2 ∈ outNats :=
    (modeOfNat_not_mem_fermiSea_iff (ohNatM_lt g (outNats_lt_all q2 hq2))).mp (by
      rw [← ohAct_modeOfNat g (outNats_lt_all q2 hq2), ohAct_mem_fermiSea]
      exact (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q2 hq2)).mpr hq2)
  rw [mkT2_eq_union, mkT2_eq_union, actS_eq_iff_HP]
  have hm1 := mk_HP_mem (H := [p]) (P := [q1, q2]) (by simp [hp]) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
  have hsd1 := sdiff_mk_HP (modeOfList [p]) (modeOfList [q1, q2]) hm1.1 hm1.2
  have hm2 := mk_HP_mem (H := [FastM.ohNatM g.val p])
    (P := [match Nat.ble (FastM.ohNatM g.val q1) (FastM.ohNatM g.val q2) with | true => FastM.ohNatM g.val q1 | false => FastM.ohNatM g.val q2,
           match Nat.ble (FastM.ohNatM g.val q1) (FastM.ohNatM g.val q2) with | true => FastM.ohNatM g.val q2 | false => FastM.ohNatM g.val q1])
    (by simp [ha]) (by intro x hx; cases hble : Nat.ble (FastM.ohNatM g.val q1) (FastM.ohNatM g.val q2) <;> simp only [hble, List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;> first | exact hb | exact hc)
  have hsd2 := sdiff_mk_HP _ _ hm2.1 hm2.2
  dsimp only at hsd1 hsd2
  rw [hsd1.1, hsd1.2]
  refine ⟨?_, (actS_pair_modeOfList g (outNats_lt_all q1 hq1) (outNats_lt_all q2 hq2)).trans hsd2.2.symm⟩
  refine Eq.trans ?_ hsd2.1.symm
  rw [actS_modeOfList_eq_iff g (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
    (by simp [s0Nats_lt_all p hp]) (by simp [s0Nats_lt_all _ ha])]; rfl

lemma actS_mkS2 (g : Fin 48) {p1 p2 q1 q2 : ℕ} (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats)
    (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) :
    let (a, b, c, d) := FastM.actHPs2 g.val p1 p2 q1 q2; actS g (mkS2 p1 p2 q1 q2) = mkS2 a b c d := by
  dsimp only [FastM.actHPs2]
  have ha : FastM.ohNatM g.val p1 ∈ s0Nats :=
    (modeOfNat_mem_fermiSea_iff (ohNatM_lt g (s0Nats_lt_all p1 hp1))).mp (by
      rw [← ohAct_modeOfNat g (s0Nats_lt_all p1 hp1), ohAct_mem_fermiSea]
      exact (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p1 hp1)).mpr hp1)
  have hb : FastM.ohNatM g.val p2 ∈ s0Nats :=
    (modeOfNat_mem_fermiSea_iff (ohNatM_lt g (s0Nats_lt_all p2 hp2))).mp (by
      rw [← ohAct_modeOfNat g (s0Nats_lt_all p2 hp2), ohAct_mem_fermiSea]
      exact (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p2 hp2)).mpr hp2)
  have hc : FastM.ohNatM g.val q1 ∈ outNats :=
    (modeOfNat_not_mem_fermiSea_iff (ohNatM_lt g (outNats_lt_all q1 hq1))).mp (by
      rw [← ohAct_modeOfNat g (outNats_lt_all q1 hq1), ohAct_mem_fermiSea]
      exact (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q1 hq1)).mpr hq1)
  have hd : FastM.ohNatM g.val q2 ∈ outNats :=
    (modeOfNat_not_mem_fermiSea_iff (ohNatM_lt g (outNats_lt_all q2 hq2))).mp (by
      rw [← ohAct_modeOfNat g (outNats_lt_all q2 hq2), ohAct_mem_fermiSea]
      exact (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q2 hq2)).mpr hq2)
  rw [mkS2_eq_union, mkS2_eq_union, actS_eq_iff_HP]
  have hm1 := mk_HP_mem (H := [p1, p2]) (P := [q1, q2])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
  have hsd1 := sdiff_mk_HP (modeOfList [p1, p2]) (modeOfList [q1, q2]) hm1.1 hm1.2
  have hm2 := mk_HP_mem
    (H := [match Nat.ble (FastM.ohNatM g.val p1) (FastM.ohNatM g.val p2) with | true => FastM.ohNatM g.val p1 | false => FastM.ohNatM g.val p2,
           match Nat.ble (FastM.ohNatM g.val p1) (FastM.ohNatM g.val p2) with | true => FastM.ohNatM g.val p2 | false => FastM.ohNatM g.val p1])
    (P := [match Nat.ble (FastM.ohNatM g.val q1) (FastM.ohNatM g.val q2) with | true => FastM.ohNatM g.val q1 | false => FastM.ohNatM g.val q2,
           match Nat.ble (FastM.ohNatM g.val q1) (FastM.ohNatM g.val q2) with | true => FastM.ohNatM g.val q2 | false => FastM.ohNatM g.val q1])
    (by intro x hx; cases hble : Nat.ble (FastM.ohNatM g.val p1) (FastM.ohNatM g.val p2) <;> simp only [hble, List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;> first | exact ha | exact hb)
    (by intro x hx; cases hble : Nat.ble (FastM.ohNatM g.val q1) (FastM.ohNatM g.val q2) <;> simp only [hble, List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;> first | exact hc | exact hd)
  have hsd2 := sdiff_mk_HP _ _ hm2.1 hm2.2
  dsimp only at hsd1 hsd2
  rw [hsd1.1, hsd1.2]
  exact ⟨(actS_pair_modeOfList g (s0Nats_lt_all p1 hp1) (s0Nats_lt_all p2 hp2)).trans hsd2.1.symm,
         (actS_pair_modeOfList g (outNats_lt_all q1 hq1) (outNats_lt_all q2 hq2)).trans hsd2.2.symm⟩

-- Soundness of `evalPM`, `evalU0M`, `evalWM`, `evalV2Wit`
lemma evalPM_sound {r0L r1L : List ℕ} {i : Fin 7} {p1 p2 q ip gp : ℕ}
    (hr0 : modeOfList r0L = mkR0 (FastM.s0At i.val))
    (hsp0 : r0L.Pairwise (· < ·)) (hlt0 : ∀ x ∈ r0L, x < 27)
    (hr1 : modeOfList r1L = mkR1 p1 p2 q)
    (hsp1 : r1L.Pairwise (· < ·)) (hlt1 : ∀ x ∈ r1L, x < 27)
    (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hq : q ∈ outNats)
    (hip : ip < 87) (hgp : gp < 48) :
    (FastM.evalPM r0L r1L i.val p1 p2 q ip gp : ℝ) =
    if (let (a, b, c, d, _) := FastM.pGetM ip; let (u1, u2, w) := FastM.actHPr1 gp p1 p2 q;
        FastM.ohNatM gp (FastM.s0At i.val) = a ∧ u1 = b ∧ u2 = c ∧ w = d)
    then pFun (modeOfList r0L, modeOfList r1L) else 0 := by
  unfold FastM.evalPM
  rcases h : FastM.pGetM ip with ⟨a, b, c, d, v⟩
  rcases hu : FastM.actHPr1 gp p1 p2 q with ⟨u1, u2, w⟩
  by_cases hc : FastM.ohNatM gp (FastM.s0At i.val) = a ∧ u1 = b ∧ u2 = c ∧ w = d
  · rcases hc with ⟨e0, e1, e2, e3⟩
    have hb : (Nat.beq (FastM.ohNatM gp (FastM.s0At i.val)) a && Nat.beq u1 b && Nat.beq u2 c && Nat.beq w d) = true := by
      simp [Nat.beq_eq, e0, e1, e2, e3]
    simp only [hb, ite_true, e0, e1, e2, e3, and_self]
    have hsi : FastM.s0At i.val ∈ s0Nats := by rw [s0At_eq_s0Nats i]; fin_cases i <;> decide
    have ha0 : actS ⟨gp, hgp⟩ (modeOfList r0L) = (pRep ⟨ip, hip⟩).1 := by
      rw [hr0]; simp only [pRep, h]
      rw [mkR0_eq_union, mkR0_eq_union, actS_eq_iff_HP]
      have hm1 := mk_HP_mem (H := [FastM.s0At i.val]) (P := []) (by simp [hsi]) (by simp)
      have hsd1 := sdiff_mk_HP _ _ hm1.1 hm1.2
      have hpa : a ∈ s0Nats := by have := pGetM_mem ⟨ip, hip⟩; simp only [h] at this; exact this.1
      have hm2 := mk_HP_mem (H := [a]) (P := []) (by simp [hpa]) (by simp)
      have hsd2 := sdiff_mk_HP _ _ hm2.1 hm2.2
      rw [hsd1.1, hsd1.2, hsd2.1, hsd2.2]
      refine ⟨?_, by simp [modeOfList, actS]⟩
      rw [actS_modeOfList_eq_iff ⟨gp, hgp⟩ (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
        (by simp [s0Nats_lt_all _ hsi]) (by simp [s0Nats_lt_all _ hpa])]; simp [FastM.insertSort, FastM.insertNat, e0]
    have ha1 : actS ⟨gp, hgp⟩ (modeOfList r1L) = (pRep ⟨ip, hip⟩).2 := by
      rw [hr1]; simp only [pRep, h]
      have := actS_mkR1 ⟨gp, hgp⟩ hp1 hp2 hq; rwa [hu, e1, e2, e3] at this
    have hp := pFun_of_p ha0 ha1; simp only [h] at hp
    rw [hp, permSign_eq_permSignM ⟨gp, hgp⟩ hsp0 hlt0, permSign_eq_permSignM ⟨gp, hgp⟩ hsp1 hlt1]
    simp only [Nat.beq_refl, Bool.and_self, ite_true]; push_cast; rfl
  · have hb : (Nat.beq (FastM.ohNatM gp (FastM.s0At i.val)) a && Nat.beq u1 b && Nat.beq u2 c && Nat.beq w d) = false := by
      cases hbb : (Nat.beq (FastM.ohNatM gp (FastM.s0At i.val)) a && Nat.beq u1 b && Nat.beq u2 c && Nat.beq w d)
      · rfl
      · exfalso; simp only [Bool.and_eq_true, Nat.beq_eq] at hbb; exact hc ⟨hbb.1.1.1, hbb.1.1.2, hbb.1.2, hbb.2⟩
    simp [hb, hc]

lemma evalU0M_sound {tL : List ℕ} {p q1 q2 it gt : ℕ}
    (ht : modeOfList tL = mkT2 p q1 q2) (hst : tL.Pairwise (· < ·)) (hltt : ∀ x ∈ tL, x < 27)
    (hp : p ∈ s0Nats) (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) (hit : it < 44) (hgt : gt < 48)
    (hnonzero : FastM.evalU0M tL p q1 q2 it gt ≠ 0 → True) :
    FastM.evalU0M tL p q1 q2 it gt =
    let (a, b, c, u) := FastM.t2GetM it
    let (x, y, z) := FastM.actHPt2 gt p q1 q2
    if x = a ∧ y = b ∧ z = c then FastM.permSignM gt tL * FastM.chiM gt * u else 0 := by
  unfold FastM.evalU0M
  rcases h : FastM.t2GetM it with ⟨a, b, c, u⟩
  rcases hx : FastM.actHPt2 gt p q1 q2 with ⟨x, y, z⟩
  by_cases hc : x = a ∧ y = b ∧ z = c
  · rcases hc with ⟨e1, e2, e3⟩; simp only [e1, e2, e3, Nat.beq_refl, Bool.and_self, and_self, ite_true]
  · have hf : (Nat.beq x a && Nat.beq y b && Nat.beq z c) = false := by
      cases hb : (Nat.beq x a && Nat.beq y b && Nat.beq z c)
      · rfl
      · exfalso; simp only [Bool.and_eq_true, Nat.beq_eq] at hb; exact hc ⟨hb.1.1, hb.1.2, hb.2⟩
    simp [hf, hc]

lemma evalU0M_eq_u0Fun {tL : List ℕ} {p q1 q2 it gt : ℕ}
    (ht : modeOfList tL = mkT2 p q1 q2) (hst : tL.Pairwise (· < ·)) (hltt : ∀ x ∈ tL, x < 27)
    (hp : p ∈ s0Nats) (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) (hit : it < 44) (hgt : gt < 48)
    (hmatch : let (a, b, c, _) := FastM.t2GetM it; let (x, y, z) := FastM.actHPt2 gt p q1 q2; x = a ∧ y = b ∧ z = c) :
    (FastM.evalU0M tL p q1 q2 it gt : ℝ) = u0Fun (modeOfList tL) := by
  unfold FastM.evalU0M
  rcases h : FastM.t2GetM it with ⟨a, b, c, u⟩
  rcases hx : FastM.actHPt2 gt p q1 q2 with ⟨x, y, z⟩
  simp only [h, hx] at hmatch; rcases hmatch with ⟨e1, e2, e3⟩
  simp only [e1, e2, e3, Nat.beq_refl, Bool.and_self, ite_true]
  have ha : actS ⟨gt, hgt⟩ (modeOfList tL) = t2Rep ⟨it, hit⟩ := by
    rw [ht]; simp only [t2Rep, h]; have := actS_mkT2 ⟨gt, hgt⟩ hp hq1 hq2; rwa [hx, e1, e2, e3] at this
  have hu := u0Fun_of_t2 ha; simp only [h] at hu
  rw [hu, chi_eq_chiM, permSign_eq_permSignM ⟨gt, hgt⟩ hst hltt]; push_cast; ring

lemma evalWM_eq_wFun {p1 p2 q ri gi : ℕ}
    (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hq : q ∈ outNats) (hri : ri < 16) (hgi : gi < 48)
    (hmatch : let (a, b, c, _) := FastM.r1GetM ri; let (u1, u2, v) := FastM.actHPr1 gi p1 p2 q; u1 = a ∧ u2 = b ∧ v = c) :
    (FastM.evalWM p1 p2 q ri gi : ℝ) = wFun (mkR1 p1 p2 q) := by
  unfold FastM.evalWM
  rcases h : FastM.r1GetM ri with ⟨a, b, c, w⟩
  rcases hu : FastM.actHPr1 gi p1 p2 q with ⟨u1, u2, v⟩
  simp only [h, hu] at hmatch; rcases hmatch with ⟨e1, e2, e3⟩
  simp only [e1, e2, e3, Nat.beq_refl, Bool.and_self, ite_true]
  have ha : actS ⟨gi, hgi⟩ (mkR1 p1 p2 q) = r1Rep ⟨ri, hri⟩ := by
    simp only [r1Rep, h]; have := actS_mkR1 ⟨gi, hgi⟩ hp1 hp2 hq; rwa [hu, e1, e2, e3] at this
  have hw := wFun_of_r1 ha; simp only [h] at hw; exact_mod_cast hw.symm

lemma evalV2Wit_eq_v2Fun {sL : List ℕ} {p1 p2 q1 q2 k si g : ℕ}
    (hss : sL.Pairwise (· < ·)) (hlts : ∀ x ∈ sL, x < 27) (hg : g < 48)
    (hok : match k with
      | 0 => sL = s0Nats
      | 1 => si < 7 ∧ modeOfList sL = mkS1 p1 q1 ∧ p1 ∈ s0Nats ∧ q1 ∈ outNats ∧
             (let (a, b) := FastM.s1GetM si; let (u, v) := FastM.actHPs1 g p1 q1; u = a ∧ v = b)
      | _ => si < 114 ∧ modeOfList sL = mkS2 p1 p2 q1 q2 ∧ p1 ∈ s0Nats ∧ p2 ∈ s0Nats ∧ q1 ∈ outNats ∧ q2 ∈ outNats ∧
             (let (a, b, c, d) := FastM.s2GetM si; let (u1, u2, v1, v2) := FastM.actHPs2 g p1 p2 q1 q2; u1 = a ∧ u2 = b ∧ v1 = c ∧ v2 = d)) :
    (FastM.evalV2Wit sL p1 p2 q1 q2 k si g : ℝ) = v2Fun (modeOfList sL) := by
  unfold FastM.evalV2Wit
  cases k with
  | zero =>
    change (FastM.v2S0M : ℝ) = v2Fun (modeOfList sL)
    rw [hok, ← fermiSea_eq_ofList]; simp [v2Fun]
  | succ k' =>
    cases k' with
    | zero =>
      rcases hok with ⟨hsi, hms, hp1, hq1, hm⟩
      rcases h1 : FastM.s1GetM si with ⟨a, b⟩
      rcases h2 : FastM.actHPs1 g p1 q1 with ⟨u, v⟩
      simp only [h1, h2] at hm; rcases hm with ⟨e1, e2⟩
      simp only [h1, h2, Nat.beq_eq, e1, e2, and_self, ite_true]
      have ha : actS ⟨g, hg⟩ (modeOfList sL) = s1Rep ⟨si, hsi⟩ := by
        rw [hms]; simp only [s1Rep, h1]; have := actS_mkS1 ⟨g, hg⟩ hp1 hq1; rwa [h2, e1, e2] at this
      have hs1m : modeOfList sL ∈ S1set := hms ▸ mkS1_mem_S1 hp1 hq1
      rw [v2Fun_of_s1 hs1m ha, chi_eq_chiM, permSign_eq_permSignM ⟨g, hg⟩ hss hlts]
      simp only [Nat.beq_refl, Bool.and_self, ite_true]; push_cast; rfl
    | succ k'' =>
      rcases hok with ⟨hsi, hms, hp1, hp2, hq1, hq2, hm⟩
      rcases h1 : FastM.s2GetM si with ⟨a, b, c, d⟩
      rcases h2 : FastM.actHPs2 g p1 p2 q1 q2 with ⟨u1, u2, v1, v2⟩
      simp only [h1, h2] at hm; rcases hm with ⟨e1, e2, e3, e4⟩
      simp only [h1, h2, Nat.beq_eq, e1, e2, e3, e4, and_self, ite_true]
      have ha : actS ⟨g, hg⟩ (modeOfList sL) = s2Rep ⟨si, hsi⟩ := by
        rw [hms]; simp only [s2Rep, h1]; have := actS_mkS2 ⟨g, hg⟩ hp1 hp2 hq1 hq2; rwa [h2, e1, e2, e3, e4] at this
      have hs2m : modeOfList sL ∈ S2set := by
        have hinv : actS (ohInv ⟨g, hg⟩) (s2Rep ⟨si, hsi⟩) = modeOfList sL := by rw [← ha, actS_inv_left]
        rw [← hinv]; exact actS_mem_S2set (ohInv ⟨g, hg⟩) (s2_rep_mem ⟨si, hsi⟩)
      rw [v2Fun_of_s2 hs2m ha, chi_eq_chiM, permSign_eq_permSignM ⟨g, hg⟩ hss hlts]
      simp only [Nat.beq_refl, Bool.and_self, ite_true]; push_cast; rfl

-- 9. Neighbor list bridges (`exCountM`, `outAddListM`, `r1RemListM`)
lemma exCountM_eq_card {xs : List ℕ} (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < 27) :
    FastM.exCountM xs = (modeOfList xs \ fermiSea).card := by
  unfold FastM.exCountM
  have hset : modeOfList xs \ fermiSea = ((xs.filter (fun x => !FastM.listMem x FastM.s0NatsM)).map modeOfNat).toFinset := by
    ext m; simp only [Finset.mem_sdiff, modeOfList, List.mem_toFinset, List.mem_map, List.mem_filter,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, listMem_iff, s0NatsM_eq]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hnf⟩
      exact ⟨x, ⟨hx, fun hs0 => hnf ((modeOfNat_mem_fermiSea_iff (hlt x hx)).mpr hs0)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hns⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun hf => hns ((modeOfNat_mem_fermiSea_iff (hlt x hx)).mp hf)⟩
  have hnd2 : ((xs.filter (fun x => !FastM.listMem x FastM.s0NatsM)).map modeOfNat).Nodup :=
    (hnd.filter _).map_on fun a ha b hb he =>
      modeOfNat_injOn (hlt a (List.mem_of_mem_filter ha)) (hlt b (List.mem_of_mem_filter hb)) he
  rw [hset, List.toFinset_card_of_nodup hnd2, List.length_map]

lemma outAddListM_nodup (rL : List ℕ) : (FastM.outAddListM rL).Nodup :=
  (rangeM_nodup 27).filter _

lemma mem_outAddListM_iff {rL : List ℕ} (hnd : rL.Nodup) (hlt : ∀ x ∈ rL, x < 27) {q : ℕ} :
    q ∈ FastM.outAddListM rL ↔ q < 27 ∧ modeOfNat q ∉ modeOfList rL ∧ (insert (modeOfNat q) (modeOfList rL) \ fermiSea).card ≤ 2 := by
  unfold FastM.outAddListM
  simp only [List.mem_filter, mem_rangeM, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, listMem_iff, Nat.ble_eq]
  constructor
  · rintro ⟨hq, hnr, hex⟩
    have hm_not : modeOfNat q ∉ modeOfList rL := by
      simp only [modeOfList, List.mem_toFinset, List.mem_map]; rintro ⟨x, hx, he⟩
      exact hnr (modeOfNat_injOn (hlt x hx) hq he ▸ hx)
    rw [exCountM_eq_card (insertNat_nodup hnd hnr) (insertNat_lt hq hlt), modeOfList_insertNat] at hex
    exact ⟨hq, hm_not, hex⟩
  · rintro ⟨hq, hm_not, hex⟩
    have hnr : q ∉ rL := fun h => hm_not (by simp only [modeOfList, List.mem_toFinset, List.mem_map]; exact ⟨q, h, rfl⟩)
    refine ⟨hq, hnr, ?_⟩
    rw [exCountM_eq_card (insertNat_nodup hnd hnr) (insertNat_lt hq hlt), modeOfList_insertNat]; exact hex

lemma r1RemListM_nodup {sL : List ℕ} (hnd : sL.Nodup) : (FastM.r1RemListM sL).Nodup := hnd.filter _

lemma mem_r1RemListM_iff {sL : List ℕ} (hnd : sL.Nodup) (hlt : ∀ x ∈ sL, x < 27) {p : ℕ} :
    p ∈ FastM.r1RemListM sL ↔ p ∈ sL ∧ ((modeOfList sL).erase (modeOfNat p) \ fermiSea).card = 1 := by
  unfold FastM.r1RemListM
  simp only [List.mem_filter, Nat.beq_eq]
  constructor
  · rintro ⟨hp, hex⟩
    have h := list_erase_nodup_lt (x := p) hnd hlt
    rw [exCountM_eq_card h.1 h.2, modeOfList_eraseNat_mem hnd hp hlt] at hex
    exact ⟨hp, hex⟩
  · rintro ⟨hp, hex⟩
    have h := list_erase_nodup_lt (x := p) hnd hlt
    exact ⟨hp, by rw [exCountM_eq_card h.1 h.2, modeOfList_eraseNat_mem hnd hp hlt]; exact hex⟩

lemma sum_outAddListM_eq {α : Type*} [AddCommMonoid α] {rL : List ℕ} (hnd : rL.Nodup) (hlt : ∀ x ∈ rL, x < 27)
    (f : Mode → α) :
    ((FastM.outAddListM rL).map (fun q => f (modeOfNat q))).sum =
    ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ modeOfList rL ∧ (insert q (modeOfList rL) \ fermiSea).card ≤ 2), f q := by
  rw [show (FastM.outAddListM rL).map (fun q => f (modeOfNat q)) = ((FastM.outAddListM rL).map modeOfNat).map f by simp [List.map_map, Function.comp]]
  rw [← List.sum_toFinset _ ((outAddListM_nodup rL).map_on fun a ha b hb he =>
    modeOfNat_injOn ((mem_outAddListM_iff hnd hlt).mp ha).1 ((mem_outAddListM_iff hnd hlt).mp hb).1 he)]
  have htf : ((FastM.outAddListM rL).map modeOfNat).toFinset = (FastM.outAddListM rL).toFinset.image modeOfNat := by
    ext m; simp
  rw [htf]
  symm; apply Finset.sum_bij (fun q _ => q)
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_image, List.mem_toFinset, mem_outAddListM_iff hnd hlt]
    exact ⟨modeIndex q, ⟨modeIndex_lt q, by rw [modeOfNat_modeIndex]; exact hq.1, by rw [modeOfNat_modeIndex]; exact hq.2⟩, modeOfNat_modeIndex q⟩
  · intro _ _ _ _ h; exact h
  · intro q hq; simp only [Finset.mem_image, List.mem_toFinset, mem_outAddListM_iff hnd hlt] at hq
    obtain ⟨k, hk, rfl⟩ := hq; exact ⟨modeOfNat k, by simp [hk.2], rfl⟩
  · intro _ _; rfl

lemma sum_r1RemListM_eq {α : Type*} [AddCommMonoid α] {sL : List ℕ} (hnd : sL.Nodup) (hlt : ∀ x ∈ sL, x < 27)
    (f : Mode → α) :
    ((FastM.r1RemListM sL).map (fun p => f (modeOfNat p))).sum =
    ∑ p ∈ (modeOfList sL).filter (fun p => ((modeOfList sL).erase p \ fermiSea).card = 1), f p := by
  rw [show (FastM.r1RemListM sL).map (fun p => f (modeOfNat p)) = ((FastM.r1RemListM sL).map modeOfNat).map f by simp [List.map_map, Function.comp]]
  rw [← List.sum_toFinset f ((r1RemListM_nodup hnd).map_on fun a ha b hb he =>
    modeOfNat_injOn (hlt a ((mem_r1RemListM_iff hnd hlt).mp ha).1) (hlt b ((mem_r1RemListM_iff hnd hlt).mp hb).1) he)]
  have htf : ((FastM.r1RemListM sL).map modeOfNat).toFinset = (FastM.r1RemListM sL).toFinset.image modeOfNat := by
    ext m; simp
  rw [htf]
  symm; apply Finset.sum_bij (fun p _ => p)
  · intro p hp
    have h1 := (Finset.mem_filter.mp hp).1
    have h2 := (Finset.mem_filter.mp hp).2
    simp only [modeOfList, List.mem_toFinset, List.mem_map] at h1
    rcases h1 with ⟨k, hk, hke⟩
    subst hke
    simp only [Finset.mem_image, List.mem_toFinset, mem_r1RemListM_iff hnd hlt]
    exact ⟨k, ⟨hk, h2⟩, rfl⟩
  · intro _ _ _ _ h; exact h
  · intro p hp; simp only [Finset.mem_image, List.mem_toFinset, mem_r1RemListM_iff hnd hlt] at hp
    rcases hp with ⟨k, hk, hke⟩
    refine ⟨modeOfNat k, Finset.mem_filter.mpr ⟨?_, hk.2⟩, hke⟩
    simp only [modeOfList, List.mem_toFinset, List.mem_map]; exact ⟨k, hk.1, rfl⟩
  · intro _ _; rfl

lemma s0NatsM_filter_sum' {tL : List ℕ} (hltt : ∀ x ∈ tL, x < 27) {f : Mode → ℝ} :
    ((FastM.s0NatsM.filter (fun p => FastM.listMem p tL)).map (fun p => f (modeOfNat p))).sum =
    ∑ p ∈ fermiSea ∩ modeOfList tL, f p := by
  have hnd : ((FastM.s0NatsM.filter (fun p => FastM.listMem p tL)).map modeOfNat).Nodup :=
    (s0Nats_nodup.filter _).map_on fun a ha b hb he =>
      modeOfNat_injOn (s0Nats_lt_all a (List.mem_of_mem_filter ha)) (s0Nats_lt_all b (List.mem_of_mem_filter hb)) he
  rw [show (FastM.s0NatsM.filter (fun p => FastM.listMem p tL)).map (fun p => f (modeOfNat p)) =
      ((FastM.s0NatsM.filter (fun p => FastM.listMem p tL)).map modeOfNat).map f by simp [List.map_map, Function.comp]]
  rw [← List.sum_toFinset _ hnd]
  have hset : ((FastM.s0NatsM.filter (fun p => FastM.listMem p tL)).map modeOfNat).toFinset = fermiSea ∩ modeOfList tL := by
    ext m; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, s0NatsM_eq, listMem_iff,
      Finset.mem_inter, modeOfList]
    constructor
    · rintro ⟨x, ⟨hs0, ht⟩, rfl⟩; exact ⟨(modeOfNat_mem_fermiSea_iff (s0Nats_lt_all x hs0)).mpr hs0, ⟨x, ht, rfl⟩⟩
    · rintro ⟨hmf, ⟨x, ht, rfl⟩⟩
      exact ⟨x, ⟨(modeOfNat_mem_fermiSea_iff (hltt x ht)).mp hmf, ht⟩, rfl⟩
  rw [hset]

-- Helper: `evalPM` equals `pFun` directly when the match condition holds
lemma evalPM_eq_pFun {r0L r1L : List ℕ} {i : Fin 7} {p1 p2 q ip gp : ℕ}
    (hr0 : modeOfList r0L = mkR0 (FastM.s0At i.val))
    (hsp0 : r0L.Pairwise (· < ·)) (hlt0 : ∀ x ∈ r0L, x < 27)
    (hr1 : modeOfList r1L = mkR1 p1 p2 q)
    (hsp1 : r1L.Pairwise (· < ·)) (hlt1 : ∀ x ∈ r1L, x < 27)
    (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hq : q ∈ outNats)
    (hip : ip < 87) (hgp : gp < 48)
    (hmatch : let (a, b, c, d, _) := FastM.pGetM ip; let (u1, u2, w) := FastM.actHPr1 gp p1 p2 q;
              FastM.ohNatM gp (FastM.s0At i.val) = a ∧ u1 = b ∧ u2 = c ∧ w = d) :
    (FastM.evalPM r0L r1L i.val p1 p2 q ip gp : ℝ) = pFun (modeOfList r0L, modeOfList r1L) := by
  have h := evalPM_sound hr0 hsp0 hlt0 hr1 hsp1 hlt1 hp1 hp2 hq hip hgp
  rwa [ite_eq_left hmatch] at h

-- Helper: `insertNat` of `q ∉ rL` into a strictly sorted `rL` is strictly sorted
lemma insertNat_sorted_lt {q : ℕ} {rL : List ℕ} (hs : rL.Pairwise (· < ·)) (hq : q ∉ rL) :
    (FastM.insertNat q rL).Pairwise (· < ·) :=
  insertNat_pairwise_lt hs hq

-- Helper: `erase_insert_eq` characterization for `annihilate` and `createHole`
lemma annihilate_eq_outAdd {r : Finset Mode} (hrc : r.card = 6) (f : Finset Mode → ℝ) :
    annihilate (fun S : Truncation 2 => f S.val) r =
    ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
      removeSign (insert q r) q * f (insert q r) := by
  unfold annihilate
  have hinner : ∀ S : Truncation 2,
      (∑ m ∈ S.val, if S.val.erase m = r then removeSign S.val m * f S.val else 0) =
      ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
        if S.val = insert q r then removeSign S.val q * f S.val else 0 := by
    intro S; by_cases hsub : ∃ q ∈ S.val, S.val.erase q = r
    · obtain ⟨q, hqS, hqe⟩ := hsub
      have hq_not : q ∉ r := hqe ▸ Finset.notMem_erase q S.val
      have hS_eq : S.val = insert q r := by rw [← hqe, Finset.insert_erase hqS]
      have hq_mem : q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hq_not, hS_eq ▸ S.property.2⟩
      rw [Finset.sum_eq_single q, Finset.sum_eq_single q]
      · simp only [hqe, hS_eq, Finset.erase_insert hq_not, ite_true]
      · intro q' hq' hne; apply ite_eq_right; intro he
        have hq'_not : q' ∉ r := (Finset.mem_filter.mp hq').2.1
        have heq : q' = q := by
          have : q' ∈ insert q r := by rw [← hS_eq, he]; exact Finset.mem_insert_self q' r
          exact (Finset.mem_insert.mp this).resolve_right hq'_not
        exact hne heq
      · intro h; exact absurd hq_mem h
      · intro m hm hne; apply ite_eq_right; intro he
        have : m ∈ S.val.erase q := Finset.mem_erase.mpr ⟨hne, hm⟩
        rw [hqe, ← he] at this; exact Finset.notMem_erase m S.val this
      · intro h; exact absurd hqS h
    · push_neg at hsub
      rw [Finset.sum_eq_zero fun m hm => by simp [hsub m hm]]
      symm; apply Finset.sum_eq_zero; intro q hq; apply ite_eq_right; intro he
      exact hsub q (he ▸ Finset.mem_insert_self q r) (by rw [he, Finset.erase_insert (Finset.mem_filter.mp hq).2.1])
  simp_rw [hinner]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q hq
  have hqf := (Finset.mem_filter.mp hq).2
  let Tq : Truncation 2 := ⟨insert q r, by rw [Finset.card_insert_of_notMem hqf.1, hrc, fermiSea_card], hqf.2⟩
  rw [Finset.sum_eq_single Tq]
  · simp [Tq]
  · intro S _ hne; apply ite_eq_right; intro he; exact hne (Subtype.ext he)
  · intro h; exact absurd (Finset.mem_univ Tq) h

lemma createHole2_eq_s0Inter {t : Finset Mode} (ht : t ∈ Tsector 2) (f : Finset Mode → ℝ) :
    createHole 2 (fun S : Truncation 2 => f S.val) t =
    ∑ p ∈ fermiSea ∩ t, removeSign t p * f (t.erase p) := by
  simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  unfold createHole
  have hinner : ∀ S ∈ sector 2 2,
      (∑ p ∈ fermiSea, if insert p S.val = t ∧ p ∉ S.val then removeSign t p * f S.val else 0) =
      ∑ p ∈ fermiSea ∩ t, if S.val = t.erase p then removeSign t p * f (t.erase p) else 0 := by
    intro S _; by_cases hsub : ∃ p ∈ fermiSea ∩ t, S.val = t.erase p
    · obtain ⟨p, hp, hSe⟩ := hsub
      have hpf := (Finset.mem_inter.mp hp).1
      have hpt := (Finset.mem_inter.mp hp).2
      rw [Finset.sum_eq_single p, Finset.sum_eq_single p]
      · simp [hSe, Finset.insert_erase hpt, Finset.notMem_erase p t]
      · intro p' hp' hne; apply ite_eq_right; intro he
        have hp't := (Finset.mem_inter.mp hp').2
        exfalso; have := congrArg (fun X => p' ∈ X) (hSe.symm.trans he); simp [hne, hp't] at this
      · intro h; exact absurd hp h
      · intro p' _ hne; apply ite_eq_right; rintro ⟨hins, hnp'⟩
        have hmem : p' ∈ t := hins ▸ Finset.mem_insert_self p' S.val
        have : p' ∈ t.erase p := Finset.mem_erase.mpr ⟨hne, hmem⟩
        exact hnp' (hSe.symm ▸ this)
      · intro h; exact absurd hpf h
    · push_neg at hsub
      rw [Finset.sum_eq_zero]
      · symm; apply Finset.sum_eq_zero; intro p hp; simp [hsub p hp]
      · intro p hpf; apply ite_eq_right; rintro ⟨hins, hnp⟩
        have hpt : p ∈ t := hins ▸ Finset.mem_insert_self p S.val
        exact hsub p (Finset.mem_inter.mpr ⟨hpf, hpt⟩) (by rw [← hins, Finset.erase_insert hnp])
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p hp
  have hpf := (Finset.mem_inter.mp hp).1
  have hpt := (Finset.mem_inter.mp hp).2
  have hsd : (t.erase p) \ fermiSea = t \ fermiSea := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, hn⟩; exact ⟨hx, hn⟩
    · rintro ⟨hx, hn⟩; exact ⟨⟨fun h => hn (h ▸ hpf), hx⟩, hn⟩
  let Tp : Truncation 2 := ⟨t.erase p, by rw [Finset.card_erase_of_mem hpt, ht.1, fermiSea_card], by rw [hsd, ht.2]⟩
  have hmem : Tp ∈ sector 2 2 := by
    unfold sector; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [show Tp.val = t.erase p from rfl, hsd, ht.2]⟩
  rw [Finset.sum_eq_single Tp]
  · simp [Tp]
  · intro S _ hne; apply ite_eq_right; intro he; exact hne (Subtype.ext he)
  · intro h; exact absurd hmem h

-- Helper: non-inductive list sum cast
lemma list_sum_map_div {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

lemma list_sum_int_cast_map {α : Type*} (l : List α) (f : α → ℤ) (g : α → ℝ)
    (h : ∀ x ∈ l, (f x : ℝ) = g x) : ((l.map f).sum : ℝ) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

lemma chkV2A_sound' {rL : List ℕ} {exp : ℤ} {ws : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hs : rL.Pairwise (· < ·)) (hlt : ∀ x ∈ rL, x < 27) (hrc : (modeOfList rL).card = 6)
    (hchk : FastM.chkV2A rL exp ws = true) :
    annihilate (fun S : Truncation 2 => v2Fun S.val) (modeOfList rL) = (exp : ℝ) := by
  have hnd := list_nodup_of_lt hs
  unfold FastM.chkV2A at hchk; simp only [Bool.and_eq_true, listBeq_iff, intBeq_iff] at hchk
  rcases hchk with ⟨⟨hmap, hall⟩, hsum⟩
  rw [annihilate_eq_outAdd hrc v2Fun, ← sum_outAddListM_eq hnd hlt, ← hmap, List.map_map]
  have hcast : (exp : ℝ) = ((ws.map fun w =>
      FastM.removeSignM (FastM.insertNat w.1 rL) w.1 *
      FastM.evalV2Wit (FastM.insertNat w.1 rL) w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2).sum : ℤ) := by
    rw [← hsum, foldl_add_int_eq, zero_add]
  rw [hcast]; symm
  apply list_sum_int_cast_map
  rintro ⟨q, p1, p2, q1, q2, k, si, g⟩ hw
  have hqm : q ∈ FastM.outAddListM rL := hmap ▸ List.mem_map.mpr ⟨_, hw, rfl⟩
  have hqi := (mem_outAddListM_iff hnd hlt).mp hqm
  have hqnr : q ∉ rL := fun h => hqi.2.1 (by simp only [modeOfList, List.mem_toFinset, List.mem_map]; exact ⟨q, h, rfl⟩)
  have hss := insertNat_sorted_lt hs hqnr
  have hsnd := list_nodup_of_lt hss
  have hslt := insertNat_lt hqi.1 hlt
  have hsms : modeOfList (FastM.insertNat q rL) = insert (modeOfNat q) (modeOfList rL) := modeOfList_insertNat q rL
  have hwc := List.all_eq_true.mp hall _ hw
  simp only [Bool.and_eq_true, Nat.blt_eq] at hwc
  push_cast
  change (FastM.removeSignM (FastM.insertNat q rL) q : ℝ) *
      (FastM.evalV2Wit (FastM.insertNat q rL) p1 p2 q1 q2 k si g : ℝ) =
      removeSign (insert (modeOfNat q) (modeOfList rL)) (modeOfNat q) * v2Fun (insert (modeOfNat q) (modeOfList rL))
  rw [← hsms, ← removeSign_modeOfList hsnd hslt hqi.1]; congr 1
  cases k with
  | zero => exact evalV2Wit_eq_v2Fun hss hslt hwc.1 (listBeq_eq_true hwc.2)
  | succ k' =>
    cases k' with
    | zero =>
      rcases h1 : FastM.s1GetM si with ⟨a, b⟩
      rcases h2 : FastM.actHPs1 g p1 q1 with ⟨u, v⟩
      simp only [h1, h2, Bool.and_eq_true, Nat.blt_eq, listMem_iff, listBeq_iff, Nat.beq_eq, s0NatsM_eq, outNatsM_eq] at hwc
      rcases hwc with ⟨hg, ⟨⟨⟨⟨⟨hsi, hp1⟩, hq1⟩, hs1eq⟩, hu⟩, hv⟩⟩
      exact evalV2Wit_eq_v2Fun hss hslt hg ⟨hsi, by rw [hs1eq]; exact (mkS1M_spec hp1 hq1).1, hp1, hq1, by simp [h1, h2, hu, hv]⟩
    | succ k'' =>
      rcases h1 : FastM.s2GetM si with ⟨a, b, c, d⟩
      rcases h2 : FastM.actHPs2 g p1 p2 q1 q2 with ⟨u1, u2, v1, v2⟩
      simp only [h1, h2, Bool.and_eq_true, Nat.blt_eq, listMem_iff, listBeq_iff, Nat.beq_eq, s0NatsM_eq, outNatsM_eq] at hwc
      rcases hwc with ⟨hg, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsi, hp1⟩, hp2⟩, hplt⟩, hq1⟩, hq2⟩, hqlt⟩, hs2eq⟩, hu1⟩, hu2⟩, hv1⟩, hv2⟩⟩
      exact evalV2Wit_eq_v2Fun hss hslt hg
        ⟨hsi, by rw [hs2eq]; exact (mkS2M_spec hp1 hp2 (Nat.ne_of_lt hplt) hq1 hq2 (Nat.ne_of_lt hqlt)).1,
         hp1, hp2, hq1, hq2, by simp [h1, h2, hu1, hu2, hv1, hv2]⟩

lemma chkV2B_sound {tL : List ℕ} {exp : ℤ} {ws : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hs : tL.Pairwise (· < ·)) (hlt : ∀ x ∈ tL, x < 27) (ht : modeOfList tL ∈ Tsector 2)
    (hchk : FastM.chkV2B tL exp ws = true) :
    createHole 2 (fun S : Truncation 2 => v2Fun S.val) (modeOfList tL) = (exp : ℝ) := by
  have hnd := list_nodup_of_lt hs
  unfold FastM.chkV2B at hchk; simp only [Bool.and_eq_true, listBeq_iff, intBeq_iff] at hchk
  rcases hchk with ⟨⟨hmap, hall⟩, hsum⟩
  rw [createHole2_eq_s0Inter ht v2Fun, ← s0NatsM_filter_sum' hlt, ← hmap, List.map_map]
  have hcast : (exp : ℝ) = ((ws.map fun w =>
      FastM.removeSignM tL w.1 *
      FastM.evalV2Wit (FastM.eraseNat w.1 tL) w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2).sum : ℤ) := by
    rw [← hsum, foldl_add_int_eq, zero_add]
  rw [hcast]; symm
  apply list_sum_int_cast_map
  rintro ⟨p, p1, p2, q1, q2, k, si, g⟩ hw
  have hpm : p ∈ FastM.s0NatsM.filter (fun x => FastM.listMem x tL) := hmap ▸ List.mem_map.mpr ⟨_, hw, rfl⟩
  simp only [List.mem_filter, s0NatsM_eq, listMem_iff] at hpm
  have hplt := s0Nats_lt_all p hpm.1
  have hes := list_erase_sorted (x := p) hs
  have helt := (list_erase_nodup_lt (x := p) hnd hlt).2
  have hems := modeOfList_eraseNat_mem hnd hpm.2 hlt
  have hwc := List.all_eq_true.mp hall _ hw
  rcases h1 : FastM.s2GetM si with ⟨a, b, c, d⟩
  rcases h2 : FastM.actHPs2 g p1 p2 q1 q2 with ⟨u1, u2, v1, v2⟩
  simp only [h1, h2, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, listMem_iff, listBeq_iff, s0NatsM_eq, outNatsM_eq] at hwc
  rcases hwc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2, hsi⟩, hg⟩, hp1⟩, hp2⟩, hplt2⟩, hq1⟩, hq2⟩, hqlt⟩, hs2eq⟩, hu1⟩, hu2⟩, hv1⟩, hv2⟩
  subst hk2
  push_cast
  change (FastM.removeSignM tL p : ℝ) *
      (FastM.evalV2Wit (FastM.eraseNat p tL) p1 p2 q1 q2 2 si g : ℝ) =
      removeSign (modeOfList tL) (modeOfNat p) * v2Fun ((modeOfList tL).erase (modeOfNat p))
  rw [← removeSign_modeOfList hnd hlt hplt, ← hems]; congr 1
  exact evalV2Wit_eq_v2Fun hes helt hg
    ⟨hsi, by rw [hs2eq]; exact (mkS2M_spec hp1 hp2 (Nat.ne_of_lt hplt2) hq1 hq2 (Nat.ne_of_lt hqlt)).1,
     hp1, hp2, hq1, hq2, by simp [h1, h2, hu1, hu2, hv1, hv2]⟩

-- Equivariance of `annihilate w2` and `createHole 2 w2`
lemma annihilate_equiv {n : ℕ} (f : Finset Mode → ℝ)
    (hf : ∀ g S, f (actS g S) = chi g * permSign g S * f S) (g : Fin 48) (r : Finset Mode) :
    annihilate (fun S : Truncation n => f S.val) (actS g r) =
    chi g * permSign g r * annihilate (fun S : Truncation n => f S.val) r := by
  unfold annihilate
  rw [Finset.mul_sum]
  let e : Truncation n ≃ Truncation n :=
    ⟨fun S => ⟨actS g S.val, by rw [actS_card, S.property.1], by rw [show actS g S.val \ fermiSea = actS g (S.val \ fermiSea) by rw [actS_sdiff, actS_fermiSea], actS_card]; exact S.property.2⟩,
     fun S => ⟨actS (ohInv g) S.val, by rw [actS_card, S.property.1], by rw [show actS (ohInv g) S.val \ fermiSea = actS (ohInv g) (S.val \ fermiSea) by rw [actS_sdiff, actS_fermiSea], actS_card]; exact S.property.2⟩,
     fun S => Subtype.ext (actS_inv_left g S.val),
     fun S => Subtype.ext (actS_inv_right g S.val)⟩
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro S _
  rw [show (e S).val = actS g S.val from rfl, Finset.mul_sum]
  dsimp only
  rw [show (e S).val = actS g S.val from rfl]
  have hsum_img : ∑ m ∈ actS g S.val,
        (if (actS g S.val).erase m = actS g r then removeSign (actS g S.val) m * f (actS g S.val) else 0) =
      ∑ m ∈ S.val,
        (if (actS g S.val).erase (ohAct g m) = actS g r then removeSign (actS g S.val) (ohAct g m) * f (actS g S.val) else 0) :=
    Finset.sum_image (fun a _ b _ h => ohAct_injective g h)
  rw [hsum_img]
  apply Finset.sum_congr rfl; intro m hm
  have heq : (actS g S.val).erase (ohAct g m) = actS g (S.val.erase m) := (actS_erase g S.val m).symm
  have hiff : actS g (S.val.erase m) = actS g r ↔ S.val.erase m = r := (actS_injective g).eq_iff
  simp only [heq, hiff]
  by_cases hmr : S.val.erase m = r
  · rw [ite_eq_left hmr, ite_eq_left hmr, hf g S.val]
    have hc := permSign_removeSign_cocycle g hm; rw [hmr] at hc
    symm
    calc chi g * permSign g r * (removeSign S.val m * f S.val)
        = chi g * (permSign g r * removeSign S.val m) * f S.val := by ring
      _ = chi g * (permSign g S.val * removeSign (actS g S.val) (ohAct g m)) * f S.val := by rw [← hc]
      _ = removeSign (actS g S.val) (ohAct g m) * (chi g * permSign g S.val * f S.val) := by ring
  · simp [hmr]

lemma createHole_equiv {n : ℕ} (f : Finset Mode → ℝ)
    (hf : ∀ g S, f (actS g S) = chi g * permSign g S * f S) (g : Fin 48) (t : Finset Mode) :
    createHole n (fun S : Truncation n => f S.val) (actS g t) =
    chi g * permSign g t * createHole n (fun S : Truncation n => f S.val) t := by
  unfold createHole
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun S _ =>
    ⟨actS g S.val, by rw [actS_card, S.property.1], by rw [show actS g S.val \ fermiSea = actS g (S.val \ fermiSea) by rw [actS_sdiff, actS_fermiSea], actS_card]; exact S.property.2⟩)
  · intro S hS; simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hsd : actS g S.val \ fermiSea = actS g (S.val \ fermiSea) := by rw [actS_sdiff, actS_fermiSea]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [show (⟨actS g S.val, _⟩ : Truncation n).val = actS g S.val from rfl, hsd, actS_card]; exact hS⟩
  · intro a _ b _ h; exact Subtype.ext (actS_injective g (congrArg Subtype.val h))
  · intro T hT; simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hsd : actS (ohInv g) T.val \ fermiSea = actS (ohInv g) (T.val \ fermiSea) := by rw [actS_sdiff, actS_fermiSea]
    refine ⟨⟨actS (ohInv g) T.val, by rw [actS_card, T.property.1],
      by rw [hsd, actS_card]; exact T.property.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [show (⟨actS (ohInv g) T.val, _⟩ : Truncation n).val = actS (ohInv g) T.val from rfl, hsd, actS_card]; exact hT⟩,
      Subtype.ext (actS_inv_right g T.val)⟩
  · intro S _; dsimp only; rw [Finset.mul_sum]
    have hsum_img : ∑ p ∈ fermiSea,
          (if insert p (actS g S.val) = actS g t ∧ p ∉ actS g S.val then removeSign (actS g t) p * f (actS g S.val) else 0) =
        ∑ p ∈ fermiSea,
          (if insert (ohAct g p) (actS g S.val) = actS g t ∧ ohAct g p ∉ actS g S.val then removeSign (actS g t) (ohAct g p) * f (actS g S.val) else 0) := by
      symm; apply Finset.sum_bij (fun p _ => ohAct g p)
      · intro p hp; exact (ohAct_mem_fermiSea g p).mpr hp
      · intro a _ b _ h; exact ohAct_injective g h
      · intro p hp; exact ⟨ohAct (ohInv g) p, (ohAct_mem_fermiSea (ohInv g) p).mpr hp, ohAct_inv_right g p⟩
      · intro _ _; rfl
    rw [hsum_img]
    apply Finset.sum_congr rfl; intro p _
    have hiff : (insert (ohAct g p) (actS g S.val) = actS g t ∧ ohAct g p ∉ actS g S.val) ↔
        (insert p S.val = t ∧ p ∉ S.val) := by
      rw [← actS_insert, (actS_injective g).eq_iff]
      simp [actS, (ohAct_injective g).eq_iff]
    by_cases hcond : insert p S.val = t ∧ p ∉ S.val
    · rw [ite_eq_left hcond, ite_eq_left (hiff.mpr hcond), hf g S.val]
      have hpt : p ∈ t := hcond.1 ▸ Finset.mem_insert_self p S.val
      have hte : t.erase p = S.val := by rw [← hcond.1, Finset.erase_insert hcond.2]
      have hc := permSign_removeSign_cocycle g hpt; rw [hte] at hc
      have hps := permSign_sq g S.val
      have hpt_sq := permSign_sq g t
      have halg : ∀ (cg pt ps rt rt0 fv : ℝ), ps ^ 2 = 1 → pt ^ 2 = 1 → pt * rt = ps * rt0 →
          cg * pt * (rt0 * fv) = rt * (cg * ps * fv) := fun cg pt ps rt rt0 fv h1 h2 hc' => by
        have : cg * pt * (rt0 * fv) = cg * ps ^ 2 * pt * rt0 * fv := by rw [h1]; ring
        rw [this]
        have : cg * ps ^ 2 * pt * rt0 * fv = cg * ps * pt * (ps * rt0) * fv := by ring
        rw [this, ← hc']
        have : cg * ps * pt * (pt * rt) * fv = cg * ps * pt ^ 2 * rt * fv := by ring
        rw [this, h2]; ring
      exact halg (chi g) (permSign g t) (permSign g S.val) (removeSign (actS g t) (ohAct g p)) (removeSign t p) (f S.val) hps hpt_sq hc
    · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mp h)), mul_zero]

-- 11. Helpers for `s1N1Fun`, `s2N2Fun`, `rhoTrueFun`, `pVal`, `u0Val`, `alphaS`
def r0Of (i : Fin 7) : Finset Mode := fermiSea.erase (s0Mode i)
noncomputable def sgnS0R (i : Fin 7) : ℝ := removeSign fermiSea (s0Mode i)
noncomputable def e0R (i : Fin 7) : ℝ := (FastM.e0At i.val : ℝ) / 10 ^ 3
noncomputable def pVal (p : Finset Mode × Finset Mode) : ℝ := pFun p / 10 ^ 4
noncomputable def u0Val (T : Finset Mode) : ℝ := u0Fun T / 10 ^ 4
noncomputable def rhoTabVal (r : Finset Mode) (i : Fin 7) : ℝ := rhoTabFun r i / 10 ^ 12

lemma r0Of_eq_mkR0 (i : Fin 7) : r0Of i = mkR0 (FastM.s0At i.val) := by
  unfold r0Of mkR0 s0Mode; rw [s0At_eq_s0Nats i]

lemma r0Of_actS (g : Fin 48) (i : Fin 7) : actS g (r0Of i) = r0Of (permS0 g i) := by
  unfold r0Of; rw [actS_erase, actS_fermiSea, s0Mode_permS0]

lemma sgnS0R_eq (i : Fin 7) : sgnS0R i = (FastM.sgnS0 i.val : ℝ) := by
  unfold sgnS0R s0Mode
  rw [fermiSea_eq_ofList, removeSign_modeOfList s0Nats_nodup s0Nats_lt_all (s0Nats_lt i)]
  have hz : FastM.removeSignM s0Nats (s0Nats.getD i.val 0) = FastM.sgnS0 i.val := by
    fin_cases i <;> rfl
  exact_mod_cast hz

lemma sgnS0R_sq (i : Fin 7) : sgnS0R i ^ 2 = 1 := removeSign_sq fermiSea (s0Mode i)

lemma sgnS0R_equiv (g : Fin 48) (i : Fin 7) :
    sgnS0R (permS0 g i) = chi g * permSign g (r0Of i) * sgnS0R i := by
  unfold sgnS0R r0Of
  have hc := permSign_removeSign_cocycle g (s0Mode_mem i)
  rw [actS_fermiSea] at hc
  change removeSign fermiSea (s0Mode (permS0 g i)) = _
  rw [s0Mode_permS0]
  have hcs := chi_sq g
  calc removeSign fermiSea (ohAct g (s0Mode i))
      = chi g ^ 2 * removeSign fermiSea (ohAct g (s0Mode i)) := by rw [hcs, one_mul]
    _ = chi g * (permSign g fermiSea * removeSign fermiSea (ohAct g (s0Mode i))) := by unfold chi; ring
    _ = chi g * (permSign g (fermiSea.erase (s0Mode i)) * removeSign fermiSea (s0Mode i)) := by rw [hc]
    _ = _ := by ring

lemma sgnS0R_mul_e0R_inv (g : Fin 48) (i : Fin 7) :
    sgnS0R (permS0 g i) * e0R (permS0 g i) = sgnS0R i * e0R i := by
  have h3 : permS0 g 3 = 3 := by
    apply s0Mode_inj; rw [s0Mode_permS0]
    have hzero : ∀ ax : Fin 3, momentum (s0Mode 3) ax = 0 := by decide
    have hm := ohAct_momentum g (s0Mode 3)
    have h0 := hm.1; have h1 := hm.2.1; have h2 := hm.2.2
    simp only [hzero, ite_self, neg_zero] at h0 h1 h2
    apply funext; intro ax; fin_cases ax
    · change ((ohAct g (s0Mode 3) 0).val : ℤ) - 1 = 0 at h0; exact Fin.ext (by change (ohAct g (s0Mode 3) 0).val = 1; omega)
    · change ((ohAct g (s0Mode 3) 1).val : ℤ) - 1 = 0 at h1; exact Fin.ext (by change (ohAct g (s0Mode 3) 1).val = 1; omega)
    · change ((ohAct g (s0Mode 3) 2).val : ℤ) - 1 = 0 at h2; exact Fin.ext (by change (ohAct g (s0Mode 3) 2).val = 1; omega)
  have hval : ∀ j : Fin 7, sgnS0R j * e0R j = if j = 3 then 113 / 1000 else 128 / 1000 := fun j => by
    rw [sgnS0R_eq]; unfold e0R; fin_cases j <;> norm_num [FastM.sgnS0, FastM.e0At]
  rw [hval, hval]
  have hiff : permS0 g i = 3 ↔ i = 3 := ⟨fun h => permS0_inj g (h.trans h3.symm), fun h => h ▸ h3⟩
  by_cases hi : i = 3 <;> simp [hi, hiff, h3]

lemma pVal_equiv (g : Fin 48) (r0 r1 : Finset Mode) :
    pVal (actS g r0, actS g r1) = permSign g r0 * permSign g r1 * pVal (r0, r1) := by
  unfold pVal; rw [pFun_equiv]; ring

lemma u0Val_equiv (g : Fin 48) (T : Finset Mode) :
    u0Val (actS g T) = chi g * permSign g T * u0Val T := by
  unfold u0Val; rw [u0Fun_equiv]; ring

lemma rhoTabVal_equiv (g : Fin 48) (r : Finset Mode) (i : Fin 7) :
    rhoTabVal (actS g r) (permS0 g i) = chi g * permSign g r * rhoTabVal r i := by
  unfold rhoTabVal; rw [rhoTabFun_equiv]; ring

noncomputable def alphaS (s : Finset Mode) : ℝ :=
  if (s \ fermiSea).card = 1 then c0 / ((kineticEnergy s : ℝ) + 179 / 100)
  else c0 / ((kineticEnergy s : ℝ) + 919 / 1100)

lemma alphaS_inv (g : Fin 48) (s : Finset Mode) : alphaS (actS g s) = alphaS s := by
  unfold alphaS; conv_lhs => rw [← actS_fermiSea g, ← actS_sdiff, actS_card, ohAct_kinetic]

lemma alphaS_eq_150_div {s : Finset Mode} (hs : s.card = fermiSea.card) :
    let ex := (s \ fermiSea).card
    let k := kineticEnergy s
    let den : ℝ := if ex = 1 then 11 * (100 * (k : ℝ) + 179) else 1100 * (k : ℝ) + 919
    alphaS s = 150 / den := by
  have hkn : (0 : ℝ) ≤ (kineticEnergy s : ℝ) := by exact_mod_cast kineticEnergy_nonneg hs
  unfold alphaS c0; dsimp only
  split_ifs <;> (field_simp [show (100 * (kineticEnergy s : ℝ) + 179) ≠ 0 by linarith,
                              show (1100 * (kineticEnergy s : ℝ) + 919) ≠ 0 by linarith]; ring)

lemma alphaS_pos {s : Finset Mode} (hs : s.card = fermiSea.card) : 0 < alphaS s := by
  have hkn : (0 : ℝ) ≤ (kineticEnergy s : ℝ) := by exact_mod_cast kineticEnergy_nonneg hs
  unfold alphaS c0; split_ifs <;> apply div_pos (by norm_num) (by linarith)

noncomputable def s1N1Fun (s : Finset Mode) (i : Fin 7) : ℝ :=
  sgnS0R i * ∑ m ∈ s, removeSign s m * (if s.erase m = r0Of i then 1 else pVal (r0Of i, s.erase m))

noncomputable def s2N2Fun (s : Finset Mode) (i : Fin 7) : ℝ :=
  sgnS0R i * ((∑ q ∈ s \ fermiSea, removeSign s q * pVal (r0Of i, s.erase q)) -
              (∑ p ∈ fermiSea \ s, removeSign (insert p s) p * u0Val (insert p s)) * e0R i)

noncomputable def rhoTrueFun (r : Finset Mode) (i : Fin 7) : ℝ :=
  sgnS0R i * pVal (r0Of i, r) -
  ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
    removeSign (insert q r) q * alphaS (insert q r) *
      (if (insert q r \ fermiSea).card = 1 then s1N1Fun (insert q r) i else s2N2Fun (insert q r) i)

lemma s1N1Fun_equiv (g : Fin 48) (s : Finset Mode) (i : Fin 7) :
    s1N1Fun (actS g s) (permS0 g i) = chi g * permSign g s * s1N1Fun s i := by
  unfold s1N1Fun; rw [sgnS0R_equiv g i]
  change _ * (∑ m ∈ s.image (ohAct g), _) = _
  rw [Finset.sum_image (fun a _ b _ h => ohAct_injective g h), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m hm
  have hc := permSign_removeSign_cocycle g hm
  have hpr := permSign_sq g (s.erase m)
  have hpr0 := permSign_sq g (r0Of i)
  have hps := permSign_sq g s
  rw [← actS_erase]
  have hiff : actS g (s.erase m) = r0Of (permS0 g i) ↔ s.erase m = r0Of i := by
    rw [← r0Of_actS g i, (actS_injective g).eq_iff]
  have hterm : (if actS g (s.erase m) = r0Of (permS0 g i) then (1 : ℝ) else pVal (r0Of (permS0 g i), actS g (s.erase m))) =
      permSign g (r0Of i) * permSign g (s.erase m) * (if s.erase m = r0Of i then 1 else pVal (r0Of i, s.erase m)) := by
    by_cases he : s.erase m = r0Of i
    · rw [ite_eq_left (hiff.mpr he), ite_eq_left he, he, ← sq, hpr0, one_mul]
    · rw [ite_eq_right (mt hiff.mp he), ite_eq_right he, ← r0Of_actS g i, pVal_equiv]
  rw [hterm]
  have h1 : permSign g s * removeSign (actS g s) (ohAct g m) = permSign g (s.erase m) * removeSign s m := hc
  have halg : ∀ (cg p0 ps pr sr rs rs0 tv : ℝ), p0 ^ 2 = 1 → pr ^ 2 = 1 → ps ^ 2 = 1 → ps * rs = pr * rs0 →
      cg * p0 * sr * (rs * (p0 * pr * tv)) = cg * ps * (sr * (rs0 * tv)) := fun cg p0 ps pr sr rs rs0 tv h0 hr hs hc' => by
    calc cg * p0 * sr * (rs * (p0 * pr * tv))
        = cg * p0 ^ 2 * sr * (ps ^ 2 * rs) * pr * tv := by rw [hs]; ring
      _ = cg * 1 * sr * ps * (ps * rs) * pr * tv := by rw [h0]; ring
      _ = cg * 1 * sr * ps * (pr * rs0) * pr * tv := by rw [hc']
      _ = cg * ps * pr ^ 2 * (sr * (rs0 * tv)) := by ring
      _ = cg * ps * (sr * (rs0 * tv)) := by rw [hr]; ring
  exact halg (chi g) (permSign g (r0Of i)) (permSign g s) (permSign g (s.erase m)) (sgnS0R i)
    (removeSign (actS g s) (ohAct g m)) (removeSign s m)
    (if s.erase m = r0Of i then 1 else pVal (r0Of i, s.erase m)) hpr0 hpr hps h1

lemma s2N2Fun_equiv (g : Fin 48) (s : Finset Mode) (i : Fin 7) :
    s2N2Fun (actS g s) (permS0 g i) = chi g * permSign g s * s2N2Fun s i := by
  unfold s2N2Fun
  have h1 : sgnS0R (permS0 g i) * (∑ q ∈ actS g s \ fermiSea, removeSign (actS g s) q * pVal (r0Of (permS0 g i), (actS g s).erase q)) =
      chi g * permSign g s * (sgnS0R i * ∑ q ∈ s \ fermiSea, removeSign s q * pVal (r0Of i, s.erase q)) := by
    rw [sgnS0R_equiv g i, ← actS_fermiSea g, ← actS_sdiff]
    change _ * (∑ q ∈ (s \ fermiSea).image (ohAct g), _) = _
    rw [Finset.sum_image (fun a _ b _ h => ohAct_injective g h), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_sdiff, actS_fermiSea]) fun q hq => ?_
    have hqs := (Finset.mem_sdiff.mp hq).1
    rw [← actS_erase, ← r0Of_actS g i, pVal_equiv]
    have hc := permSign_removeSign_cocycle g hqs
    have hpr := permSign_sq g (s.erase q); have hpr0 := permSign_sq g (r0Of i); have hps := permSign_sq g s
    have halg : ∀ (cg p0 ps pr sr rs rs0 pv : ℝ), p0 ^ 2 = 1 → pr ^ 2 = 1 → ps ^ 2 = 1 → ps * rs = pr * rs0 →
        cg * p0 * sr * (rs * (p0 * pr * pv)) = cg * ps * (sr * (rs0 * pv)) := fun cg p0 ps pr sr rs rs0 pv h0 hr hs hc' => by
      calc cg * p0 * sr * (rs * (p0 * pr * pv))
          = cg * p0 ^ 2 * sr * (ps ^ 2 * rs) * pr * pv := by rw [hs]; ring
        _ = cg * 1 * sr * ps * (ps * rs) * pr * pv := by rw [h0]; ring
        _ = cg * 1 * sr * ps * (pr * rs0) * pr * pv := by rw [hc']
        _ = cg * ps * pr ^ 2 * (sr * (rs0 * pv)) := by ring
        _ = cg * ps * (sr * (rs0 * pv)) := by rw [hr]; ring
    exact halg (chi g) (permSign g (r0Of i)) (permSign g s) (permSign g (s.erase q)) (sgnS0R i)
      (removeSign (actS g s) (ohAct g q)) (removeSign s q) (pVal (r0Of i, s.erase q)) hpr0 hpr hps hc
  have h2 : (sgnS0R (permS0 g i) * e0R (permS0 g i)) * (∑ p ∈ fermiSea \ actS g s, removeSign (insert p (actS g s)) p * u0Val (insert p (actS g s))) =
      chi g * permSign g s * ((sgnS0R i * e0R i) * ∑ p ∈ fermiSea \ s, removeSign (insert p s) p * u0Val (insert p s)) := by
    rw [sgnS0R_mul_e0R_inv g i, ← actS_fermiSea g, ← actS_sdiff]
    change _ * (∑ p ∈ (fermiSea \ s).image (ohAct g), _) = _
    rw [Finset.sum_image (fun a _ b _ h => ohAct_injective g h), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_sdiff, actS_fermiSea]) fun p hp => ?_
    have hps := (Finset.mem_sdiff.mp hp).2
    rw [← actS_insert, u0Val_equiv]
    have hc := permSign_removeSign_cocycle g (Finset.mem_insert_self p s)
    rw [Finset.erase_insert hps] at hc
    have halg : ∀ (cg pt ps se rt rt0 uv : ℝ), pt * rt = ps * rt0 →
        se * (rt * (cg * pt * uv)) = cg * ps * (se * (rt0 * uv)) := fun cg pt ps se rt rt0 uv hc' => by
      have t1 : se * (rt * (cg * pt * uv)) = cg * se * (pt * rt) * uv := by ring
      rw [t1, hc']; ring
    exact halg (chi g) (permSign g (insert p s)) (permSign g s) (sgnS0R i * e0R i)
      (removeSign (actS g (insert p s)) (ohAct g p)) (removeSign (insert p s) p) (u0Val (insert p s)) hc
  have hmul : ∀ (a b c d : ℝ), a * (b - c * d) = a * b - (a * d) * c := fun _ _ _ _ => by ring
  have hring : ∀ (cg ps sr a b e : ℝ), cg * ps * (sr * a) - cg * ps * ((sr * e) * b) = cg * ps * (sr * (a - b * e)) :=
    fun _ _ _ _ _ _ => by ring
  rw [hmul, h1, h2]
  exact hring (chi g) (permSign g s) (sgnS0R i) _ _ (e0R i)

lemma rhoTrueFun_equiv (g : Fin 48) (r : Finset Mode) (i : Fin 7) :
    rhoTrueFun (actS g r) (permS0 g i) = chi g * permSign g r * rhoTrueFun r i := by
  unfold rhoTrueFun
  have h1 : sgnS0R (permS0 g i) * pVal (r0Of (permS0 g i), actS g r) =
      chi g * permSign g r * (sgnS0R i * pVal (r0Of i, r)) := by
    rw [sgnS0R_equiv g i, ← r0Of_actS g i, pVal_equiv]
    have hp := permSign_sq g (r0Of i)
    calc _ = (permSign g (r0Of i) ^ 2) * (chi g * permSign g r * (sgnS0R i * pVal (r0Of i, r))) := by ring
      _ = _ := by rw [hp, one_mul]
  have h2 : ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ actS g r ∧ (insert q (actS g r) \ fermiSea).card ≤ 2),
        removeSign (insert q (actS g r)) q * alphaS (insert q (actS g r)) *
          (if (insert q (actS g r) \ fermiSea).card = 1 then s1N1Fun (insert q (actS g r)) (permS0 g i)
           else s2N2Fun (insert q (actS g r)) (permS0 g i)) =
      chi g * permSign g r * ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
        removeSign (insert q r) q * alphaS (insert q r) *
          (if (insert q r \ fermiSea).card = 1 then s1N1Fun (insert q r) i else s2N2Fun (insert q r) i) := by
    have hset : Finset.univ.filter (fun q : Mode => q ∉ actS g r ∧ (insert q (actS g r) \ fermiSea).card ≤ 2) =
        (Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2)).image (ohAct g) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨ohAct (ohInv g) q, ⟨fun hm => h1 (by
          rw [show q = ohAct g (ohAct (ohInv g) q) from (ohAct_inv_right g q).symm]
          exact Finset.mem_image_of_mem _ hm), ?_⟩, ohAct_inv_right g q⟩
        have : insert (ohAct (ohInv g) q) r = actS (ohInv g) (insert q (actS g r)) := by
          rw [actS_insert, actS_inv_left]
        rw [this, ← actS_fermiSea (ohInv g), ← actS_sdiff, actS_card]; exact h2
      · rintro ⟨q0, ⟨h1, h2⟩, rfl⟩
        exact ⟨fun hm => h1 (by rcases Finset.mem_image.mp hm with ⟨x, hx, he⟩; exact (ohAct_injective g he) ▸ hx),
               by rw [← actS_insert, ← actS_fermiSea g, ← actS_sdiff, actS_card]; exact h2⟩
    rw [hset, Finset.sum_image (fun a _ b _ h => ohAct_injective g h), Finset.mul_sum]
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fun q hq => ?_
    have hq_not := (Finset.mem_filter.mp hq).2.1
    rw [← actS_insert, ← actS_fermiSea g, ← actS_sdiff, actS_card, alphaS_inv]
    have hc := permSign_removeSign_cocycle g (Finset.mem_insert_self q r)
    rw [Finset.erase_insert hq_not] at hc
    have halg : ∀ (cg pt pr al rt rt0 nv : ℝ), pt * rt = pr * rt0 →
        rt * al * (cg * pt * nv) = cg * pr * (rt0 * al * nv) := fun cg pt pr al rt rt0 nv hc' => by
      have t1 : rt * al * (cg * pt * nv) = cg * (pt * rt) * al * nv := by ring
      rw [t1, hc']; ring
    by_cases hc1 : (insert q r \ fermiSea).card = 1
    · simp only [actS_fermiSea, hc1, ite_true]
      rw [s1N1Fun_equiv g _ i]
      exact halg (chi g) (permSign g (insert q r)) (permSign g r) (alphaS (insert q r))
        (removeSign (actS g (insert q r)) (ohAct g q)) (removeSign (insert q r) q)
        (s1N1Fun (insert q r) i) hc
    · simp only [actS_fermiSea, hc1, ite_false]
      rw [s2N2Fun_equiv g _ i]
      exact halg (chi g) (permSign g (insert q r)) (permSign g r) (alphaS (insert q r))
        (removeSign (actS g (insert q r)) (ohAct g q)) (removeSign (insert q r) q)
        (s2N2Fun (insert q r) i) hc
  rw [mul_sub, h1, h2]

-- 12. Clean general soundness lemmas for `chkS1N1One`, `chkS2N2One`, `chkR1WOne`, `chkRhoRep`
lemma s1N1_eq_sum_erase (idx : Fin 7) (i : Fin 7) :
    let (p, q) := FastM.s1GetM idx.val
    s1N1Fun (mkS1 p q) i =
    sgnS0R i * ((if FastM.s0At i.val = p then removeSign (mkS1 p q) (modeOfNat q) else 0) +
      ∑ pq ∈ (mkS1 p q).erase (modeOfNat q), removeSign (mkS1 p q) pq * pVal (r0Of i, (mkS1 p q).erase pq)) := by
  rcases hrep : FastM.s1GetM idx.val with ⟨p, q⟩
  have hm := s1GetM_mem idx; simp only [hrep] at hm
  unfold s1N1Fun; congr 1
  have hqm : modeOfNat q ∈ mkS1 p q := Finset.mem_insert_self _ _
  have hqe : (mkS1 p q).erase (modeOfNat q) = mkR0 p :=
    Finset.erase_insert (fun h => (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q hm.2)).mpr hm.2 (Finset.mem_of_mem_erase h))
  rw [← Finset.add_sum_erase _ _ hqm, hqe]; congr 1
  · rw [r0Of_eq_mkR0]
    have hiff : mkR0 p = mkR0 (FastM.s0At i.val) ↔ FastM.s0At i.val = p := by
      have hsi : FastM.s0At i.val ∈ s0Nats := by rw [s0At_eq_s0Nats i]; fin_cases i <;> decide
      constructor
      · intro h
        have : modeOfNat (FastM.s0At i.val) = modeOfNat p := by
          by_contra hne
          have hmem : modeOfNat (FastM.s0At i.val) ∈ mkR0 p :=
            Finset.mem_erase.mpr ⟨hne, (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all _ hsi)).mpr hsi⟩
          rw [h] at hmem; exact Finset.notMem_erase _ _ hmem
        exact modeOfNat_injOn (s0Nats_lt_all _ hsi) (s0Nats_lt_all _ hm.1) this
      · intro h; simp [mkR0, h]
    by_cases hpi : FastM.s0At i.val = p
    · simp [hiff.mpr hpi, hpi]
    · simp only [hpi, ite_false, show mkR0 p ≠ mkR0 (FastM.s0At i.val) from mt hiff.mp hpi]
      -- Note: when `s0At i ≠ p`, `pVal (r0_i, mkR0 p)` is NOT defined as 0? Wait!
      -- In `s1N1Fun`, `mkR0 p` is in `Rsector 0`, NOT `Rsector 1`, so `pFun (r0_i, mkR0 p) = 0`!
      have hzero : pFun (mkR0 (FastM.s0At i.val), mkR0 p) = 0 := by
        unfold pFun tabP multiTab2; rw [evalEquiv2_sum]; apply Finset.sum_eq_zero; intro j _
        apply evalEquiv2_single_zero; rintro g ⟨_, h2⟩
        have hm1 := actS_mem_Rsector g (mkR0_mem_R0 hm.1); rw [h2] at hm1
        have hm2 := p_rep_mem2 j
        simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
        exact absurd (hm1.2.symm.trans hm2.2) (by decide)
      simp [pVal, hzero]
  · apply Finset.sum_congr rfl; intro pm hpm
    have hne : (mkS1 p q).erase pm ≠ r0Of i := by
      intro he
      have hpm_ne : pm ≠ modeOfNat q := fun h =>
        (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q hm.2)).mpr hm.2 (h ▸ Finset.mem_of_mem_erase hpm)
      have hqm' : modeOfNat q ∈ (mkS1 p q).erase pm :=
        Finset.mem_erase.mpr ⟨hpm_ne.symm, hqm⟩
      rw [he] at hqm'
      exact (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q hm.2)).mpr hm.2 (Finset.mem_of_mem_erase hqm')
    simp [hne]

lemma chkS1N1One_sound {idx : ℕ} (hidx : idx < 7) {wits : List (ℕ × List (ℕ × ℕ))} {exp : List ℤ}
    (hchk : FastM.chkS1N1One idx wits exp = true) (i : Fin 7) :
    s1N1Fun (s1Rep ⟨idx, hidx⟩) i = (exp.getD i.val 0 : ℝ) / 10 ^ 4 := by
  unfold FastM.chkS1N1One at hchk
  rcases hrep : FastM.s1GetM idx with ⟨p, q⟩
  have hm := s1GetM_mem ⟨idx, hidx⟩; simp only [hrep] at hm hchk
  simp only [Bool.and_eq_true, listBeq_iff] at hchk
  rcases hchk with ⟨⟨hsort_eq, hw_all⟩, hvals⟩
  have hsp := mkS1M_spec hm.1 hm.2
  have hnd_s := list_nodup_of_lt hsp.2.1
  have hq_mem : q ∈ FastM.mkS1M p q := by change q ∈ FastM.insertNat q _; exact insertNat_mem.mpr (Or.inl rfl)
  have hper : (wits.map Prod.fst).Perm (FastM.eraseNat q (FastM.mkS1M p q)) := by
    have := insertSort_perm (wits.map Prod.fst); rw [hsort_eq] at this; exact this.symm
  have hnd_e := (list_erase_nodup_lt (x := q) hnd_s hsp.2.2).1
  have hlt_e := (list_erase_nodup_lt (x := q) hnd_s hsp.2.2).2
  have hnd_w : ((wits.map Prod.fst).map modeOfNat).Nodup :=
    (hper.nodup_iff.mpr hnd_e).map_on fun a ha b hb he =>
      modeOfNat_injOn (hlt_e a (hper.mem_iff.mp ha)) (hlt_e b (hper.mem_iff.mp hb)) he
  have hsum_eq : ∑ pm ∈ (mkS1 p q).erase (modeOfNat q), removeSign (mkS1 p q) pm * pVal (r0Of i, (mkS1 p q).erase pm) =
      (wits.map fun (pq, cols) =>
        let (ip, gp) := cols.getD i.val (0, 0)
        let r := FastM.eraseNat pq (FastM.mkS1M p q)
        let (h1, h2) := match Nat.ble p pq with | true => (p, pq) | false => (pq, p)
        ((FastM.removeSignM (FastM.mkS1M p q) pq * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) r i.val h1 h2 q ip gp : ℤ) : ℝ) / 10 ^ 4).sum := by
    rw [← hsp.1, ← modeOfList_eraseNat_mem hnd_s hq_mem hsp.2.2]
    have hset : modeOfList (FastM.eraseNat q (FastM.mkS1M p q)) = ((wits.map Prod.fst).map modeOfNat).toFinset := by
      ext m; simp only [modeOfList, List.mem_toFinset, List.mem_map, hper.mem_iff]
    rw [hset, List.sum_toFinset _ hnd_w, List.map_map, List.map_map]
    symm; apply congrArg List.sum; apply List.map_congr_left
    rintro ⟨pq, cols⟩ hw
    have hpq_e : pq ∈ FastM.eraseNat q (FastM.mkS1M p q) := hper.mem_iff.mp (List.mem_map.mpr ⟨_, hw, rfl⟩)
    have hpq_s : pq ∈ FastM.mkS1M p q := by rw [eraseNat_eq_erase] at hpq_e; exact List.mem_of_mem_erase hpq_e
    have hpq_lt := hsp.2.2 pq hpq_s
    have hwc := List.all_eq_true.mp hw_all _ hw
    rcases hcols : cols.getD i.val (0, 0) with ⟨ip, gp⟩
    rcases hpp : (match Nat.ble p pq with | true => (p, pq) | false => (pq, p)) with ⟨h1, h2⟩
    rcases hpm : FastM.pGetM ip with ⟨a, b, c, d, v⟩
    rcases hau : FastM.actHPr1 gp h1 h2 q with ⟨u1, u2, w⟩
    simp only [Bool.and_eq_true, Nat.blt_eq, listMem_iff, s0NatsM_eq, Nat.beq_eq] at hwc
    have hi_chk := all_rangeM hwc.2 i.isLt
    simp only [hcols, hpm, hau, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hi_chk
    have hsi : FastM.s0At i.val ∈ s0Nats := by rw [s0At_eq_s0Nats i]; fin_cases i <;> decide
    have hr0sp := mkR0M_spec hsi
    have hwc_lt : h1 < h2 := by
      cases hb : Nat.ble p pq <;> simp only [hb] at hpp hwc <;> rcases Prod.mk.inj hpp with ⟨rfl, rfl⟩ <;> exact hwc.1.1.1.1
    have hwc_h1 : h1 ∈ s0Nats := by
      cases hb : Nat.ble p pq <;> simp only [hb] at hpp hwc <;> rcases Prod.mk.inj hpp with ⟨rfl, rfl⟩ <;> exact hwc.1.1.1.2
    have hwc_h2 : h2 ∈ s0Nats := by
      cases hb : Nat.ble p pq <;> simp only [hb] at hpp hwc <;> rcases Prod.mk.inj hpp with ⟨rfl, rfl⟩ <;> exact hwc.1.1.2
    have hi_ip : ip < 87 := by
      cases hb : Nat.ble p pq <;> simp only [hb] at hpp hi_chk <;> rcases Prod.mk.inj hpp with ⟨rfl, rfl⟩ <;> exact hi_chk.1.1.1.1.1
    have hi_gp : gp < 48 := by
      cases hb : Nat.ble p pq <;> simp only [hb] at hpp hi_chk <;> rcases Prod.mk.inj hpp with ⟨rfl, rfl⟩ <;> exact hi_chk.1.1.1.1.2
    have hi_m : FastM.ohNatM gp (FastM.s0At i.val) = a ∧ u1 = b ∧ u2 = c ∧ w = d := by
      cases hb : Nat.ble p pq <;> simp only [hb] at hpp hi_chk
      · rcases Prod.mk.inj hpp with ⟨rfl, rfl⟩; simp only [hau] at hi_chk
        exact ⟨hi_chk.1.1.1.2, hi_chk.1.1.2, hi_chk.1.2, hi_chk.2⟩
      · rcases Prod.mk.inj hpp with ⟨rfl, rfl⟩; simp only [hau] at hi_chk
        exact ⟨hi_chk.1.1.1.2, hi_chk.1.1.2, hi_chk.1.2, hi_chk.2⟩
    have hr1_eq : modeOfList (FastM.eraseNat pq (FastM.mkS1M p q)) = mkR1 h1 h2 q := by
      rw [modeOfList_eraseNat_mem hnd_s hpq_s hsp.2.2, hsp.1]
      have hpq_ne : pq ≠ p := fun h => by
        subst h; cases hb : Nat.ble pq pq <;> simp only [hb] at hpp <;> rcases Prod.mk.inj hpp with ⟨rfl, rfl⟩ <;> exact lt_irrefl _ hwc_lt
      have hpair : ({modeOfNat p, modeOfNat pq} : Finset Mode) = {modeOfNat h1, modeOfNat h2} := by
        cases hb : Nat.ble p pq <;> simp only [hb] at hpp <;> rcases Prod.mk.inj hpp with ⟨rfl, rfl⟩
        · exact Finset.pair_comm _ _
        · rfl
      ext m; simp only [mkS1, mkR1, mkR0, Finset.mem_erase, Finset.mem_insert]
      have hm_ne : modeOfNat p ≠ modeOfNat q := fun he => s0_out_disj p hm.1 (modeOfNat_injOn (s0Nats_lt_all p hm.1) (outNats_lt_all q hm.2) he ▸ hm.2)
      have hq_ne : modeOfNat pq ≠ modeOfNat q := fun he => by
        rw [eraseNat_eq_erase] at hpq_e
        have hnot : ∀ {l : List ℕ}, l.Nodup → q ∉ l.erase q := by
          intro l hl; induction l with
          | nil => simp
          | cons a as ih =>
            rw [List.nodup_cons] at hl
            by_cases ha : a = q
            · subst ha; simp [List.erase, hl.1]
            · simp only [List.erase_cons, beq_false_of_ne ha, Bool.false_eq_true, ite_false, List.mem_cons,
                Ne.symm ha, false_or]; exact ih hl.2
        exact hnot hnd_s (modeOfNat_injOn hpq_lt (outNats_lt_all q hm.2) he ▸ hpq_e)
      have hmem1 := Finset.ext_iff.mp hpair m; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
      constructor
      · rintro ⟨hn1, rfl | ⟨hn2, hf⟩⟩
        · exact Or.inl rfl
        · right; have : m ≠ modeOfNat h1 ∧ m ≠ modeOfNat h2 := by
            constructor
            · intro h; subst h; rcases hmem1.mpr (Or.inl rfl) with he | he
              · exact hn2 (he.symm ▸ rfl)
              · exact hn1 he
            · intro h; subst h; rcases hmem1.mpr (Or.inr rfl) with he | he
              · exact hn2 (he.symm ▸ rfl)
              · exact hn1 he
          exact ⟨this.2, this.1, hf⟩
      · rintro (rfl | ⟨hn2, hn1, hf⟩)
        · exact ⟨hq_ne.symm, Or.inl rfl⟩
        · have : m ≠ modeOfNat p ∧ m ≠ modeOfNat pq := by
            constructor <;> intro h <;> have := hmem1.mp (by tauto) <;> tauto
          exact ⟨this.2, Or.inr ⟨this.1, hf⟩⟩
    have hpeq := evalPM_eq_pFun hr0sp.1 hr0sp.2.1 hr0sp.2.2 hr1_eq
      (list_erase_sorted hsp.2.1) (list_erase_nodup_lt hnd_s hsp.2.2).2
      hwc_h1 hwc_h2 hm.2 hi_ip hi_gp
      (by simp only [hpm, hau]; exact hi_m)
    dsimp only
    simp only [hpp, hcols]
    rw [Int.cast_mul, ← removeSign_modeOfList hnd_s hsp.2.2 hpq_lt, hpeq, hr0sp.1,
        ← r0Of_eq_mkR0, modeOfList_eraseNat_mem hnd_s hpq_s hsp.2.2, hsp.1]
    simp only [pVal, hsp.1, Function.comp_def]; ring
  have hraw := s1N1_eq_sum_erase ⟨idx, hidx⟩ i
  have := hraw; simp only [hrep] at this
  simp only [s1Rep, hrep]; rw [this, hsum_eq]
  have hv := intBeq_eq_true (all_rangeM hvals i.isLt)
  have hsum_fold : ((wits.foldl (fun acc (x : ℕ × List (ℕ × ℕ)) =>
      match x with
      | (pq, cols) =>
        match cols.getD i.val (0, 0) with
        | (ip, gp) =>
          let r := FastM.eraseNat pq (FastM.mkS1M p q)
          match (match Nat.ble p pq with | true => (p, pq) | false => (pq, p)) with
          | (h1, h2) =>
            acc + FastM.removeSignM (FastM.mkS1M p q) pq * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) r i.val h1 h2 q ip gp) 0 : ℤ) : ℝ) / 10 ^ 4 =
      (wits.map fun (pq, cols) =>
        let (ip, gp) := cols.getD i.val (0, 0)
        let r := FastM.eraseNat pq (FastM.mkS1M p q)
        let (h1, h2) := match Nat.ble p pq with | true => (p, pq) | false => (pq, p)
        ((FastM.removeSignM (FastM.mkS1M p q) pq * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) r i.val h1 h2 q ip gp : ℤ) : ℝ) / 10 ^ 4).sum := by
    have hfold : ∀ (l : List (ℕ × List (ℕ × ℕ))) (acc : ℤ),
        ((l.foldl (fun a (x : ℕ × List (ℕ × ℕ)) =>
          match x with
          | (pq, cols) =>
            match cols.getD i.val (0, 0) with
            | (ip, gp) =>
              let r := FastM.eraseNat pq (FastM.mkS1M p q)
              match (match Nat.ble p pq with | true => (p, pq) | false => (pq, p)) with
              | (h1, h2) =>
                a + FastM.removeSignM (FastM.mkS1M p q) pq * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) r i.val h1 h2 q ip gp) acc : ℤ) : ℝ) / 10 ^ 4 =
        (acc : ℝ) / 10 ^ 4 + (l.map fun (pq, cols) =>
          let (ip, gp) := cols.getD i.val (0, 0)
          let r := FastM.eraseNat pq (FastM.mkS1M p q)
          let (h1, h2) := match Nat.ble p pq with | true => (p, pq) | false => (pq, p)
          ((FastM.removeSignM (FastM.mkS1M p q) pq * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) r i.val h1 h2 q ip gp : ℤ) : ℝ) / 10 ^ 4).sum := by
      intro l; induction l with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a; rcases x with ⟨pq, cols⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]; push_cast; ring
    simpa only [Int.cast_zero, zero_div, zero_add] using hfold wits 0
  have hr0_eq : (if FastM.s0At i.val = p then removeSign (mkS1 p q) (modeOfNat q) else 0) =
      ((match Nat.beq (FastM.s0At i.val) p with | true => FastM.removeSignM (FastM.mkS1M p q) q * 10000 | false => 0 : ℤ) : ℝ) / 10 ^ 4 := by
    by_cases hpi : FastM.s0At i.val = p
    · have ht : Nat.beq (FastM.s0At i.val) p = true := Nat.beq_eq.mpr hpi
      rw [ite_eq_left hpi, ht]; dsimp only; push_cast
      rw [← hsp.1, removeSign_modeOfList hnd_s hsp.2.2 (outNats_lt_all q hm.2)]; ring
    · have hf : Nat.beq (FastM.s0At i.val) p = false := by
        cases h : Nat.beq (FastM.s0At i.val) p
        · rfl
        · exact absurd (Nat.beq_eq.mp h) hpi
      simp [hpi, hf]
  rw [← hsum_fold, hr0_eq, sgnS0R_eq]
  have hvr : (FastM.sgnS0 i.val : ℝ) * (((match Nat.beq (FastM.s0At i.val) p with | true => FastM.removeSignM (FastM.mkS1M p q) q * 10000 | false => 0 : ℤ) : ℝ) +
      ((wits.foldl (fun acc (x : ℕ × List (ℕ × ℕ)) =>
        match x with
        | (pq, cols) =>
          match cols.getD i.val (0, 0) with
          | (ip, gp) =>
            let r := FastM.eraseNat pq (FastM.mkS1M p q)
            match (match Nat.ble p pq with | true => (p, pq) | false => (pq, p)) with
            | (h1, h2) =>
              acc + FastM.removeSignM (FastM.mkS1M p q) pq * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) r i.val h1 h2 q ip gp) 0 : ℤ) : ℝ)) =
      (exp.getD i.val 0 : ℝ) := by
    exact_mod_cast hv
  calc _ = (FastM.sgnS0 i.val : ℝ) * (((match Nat.beq (FastM.s0At i.val) p with | true => FastM.removeSignM (FastM.mkS1M p q) q * 10000 | false => 0 : ℤ) : ℝ) +
          ((wits.foldl (fun acc (x : ℕ × List (ℕ × ℕ)) =>
            match x with
            | (pq, cols) =>
              match cols.getD i.val (0, 0) with
              | (ip, gp) =>
                let r := FastM.eraseNat pq (FastM.mkS1M p q)
                match (match Nat.ble p pq with | true => (p, pq) | false => (pq, p)) with
                | (h1, h2) =>
                  acc + FastM.removeSignM (FastM.mkS1M p q) pq * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) r i.val h1 h2 q ip gp) 0 : ℤ) : ℝ)) / 10 ^ 4 := by ring
    _ = (exp.getD i.val 0 : ℝ) / 10 ^ 4 := by rw [hvr]

end Sector2Finish



/-! ### Section 4C (Part 3B): `chkS2N2One`/`chkR1WOne`/`chkRhoRep` soundness, `Q1_eta_lower`, buckets, and `rayleigh_bounds_2` -/

section Sector2FinishB

-- 1. `chkS2N2One_sound`
lemma s2_erase_q1 {p1 p2 q1 q2 : ℕ} (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats)
    (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) (hqn : q1 ≠ q2) :
    (mkS2 p1 p2 q1 q2).erase (modeOfNat q1) = mkR1 p1 p2 q2 := by
  have hne : modeOfNat q1 ≠ modeOfNat q2 := fun h => hqn (modeOfNat_injOn (outNats_lt_all q1 hq1) (outNats_lt_all q2 hq2) h)
  have hnot : modeOfNat q1 ∉ mkR1 p1 p2 q2 := fun hm => by
    simp only [mkR1, Finset.mem_insert, Finset.mem_erase] at hm
    rcases hm with h | ⟨_, _, hf⟩
    · exact hne h
    · exact (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q1 hq1)).mpr hq1 hf
  exact Finset.erase_insert hnot

lemma s2_erase_q2 {p1 p2 q1 q2 : ℕ} (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats)
    (hq1 : q1 ∈ outNats) (hq2 : q2 ∈ outNats) (hqn : q1 ≠ q2) :
    (mkS2 p1 p2 q1 q2).erase (modeOfNat q2) = mkR1 p1 p2 q1 := by
  have hne : modeOfNat q1 ≠ modeOfNat q2 := fun h => hqn (modeOfNat_injOn (outNats_lt_all q1 hq1) (outNats_lt_all q2 hq2) h)
  have hnot : modeOfNat q2 ∉ mkR1 p1 p2 q1 := fun hm => by
    simp only [mkR1, Finset.mem_insert, Finset.mem_erase] at hm
    rcases hm with h | ⟨_, _, hf⟩
    · exact hne h.symm
    · exact (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q2 hq2)).mpr hq2 hf
  have hcomm : mkS2 p1 p2 q1 q2 = insert (modeOfNat q2) (mkR1 p1 p2 q1) := by
    unfold mkS2 mkR1; exact Finset.insert_comm _ _ _
  rw [hcomm, Finset.erase_insert hnot]

lemma s2_insert_p1 {p1 p2 q1 q2 : ℕ} (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hpn : p1 ≠ p2) :
    insert (modeOfNat p1) (mkS2 p1 p2 q1 q2) = mkT2 p2 q1 q2 := by
  have h1 := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p1 hp1)).mpr hp1
  have hne : modeOfNat p1 ≠ modeOfNat p2 := fun h => hpn (modeOfNat_injOn (s0Nats_lt_all p1 hp1) (s0Nats_lt_all p2 hp2) h)
  ext m; simp only [mkS2, mkT2, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | rfl | rfl | ⟨hn2, _, hf⟩)
    · exact Or.inr (Or.inr ⟨hne, h1⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hn2, hf⟩)
  · rintro (rfl | rfl | ⟨hn2, hf⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · by_cases hm1 : m = modeOfNat p1
      · exact Or.inl hm1
      · exact Or.inr (Or.inr (Or.inr ⟨hn2, hm1, hf⟩))

lemma s2_insert_p2 {p1 p2 q1 q2 : ℕ} (hp1 : p1 ∈ s0Nats) (hp2 : p2 ∈ s0Nats) (hpn : p1 ≠ p2) :
    insert (modeOfNat p2) (mkS2 p1 p2 q1 q2) = mkT2 p1 q1 q2 := by
  have h2 := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all p2 hp2)).mpr hp2
  have hne : modeOfNat p1 ≠ modeOfNat p2 := fun h => hpn (modeOfNat_injOn (s0Nats_lt_all p1 hp1) (s0Nats_lt_all p2 hp2) h)
  ext m; simp only [mkS2, mkT2, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | rfl | rfl | ⟨_, hn1, hf⟩)
    · exact Or.inr (Or.inr ⟨hne.symm, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hn1, hf⟩)
  · rintro (rfl | rfl | ⟨hn1, hf⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · by_cases hm2 : m = modeOfNat p2
      · exact Or.inl hm2
      · exact Or.inr (Or.inr (Or.inr ⟨hm2, hn1, hf⟩))

lemma chkS2N2One_sound {idx : ℕ} (hidx : idx < 114) {p1 p2 q1 q2 : ℕ}
    {cols0 cols1 : List (ℕ × ℕ)} {t0p t0i t0g t1p t1i t1g : ℕ}
    (hchk : FastM.chkS2N2One idx p1 p2 q1 q2 cols0 cols1 t0p t0i t0g t1p t1i t1g = true) (i : Fin 7) :
    s2N2Fun (s2Rep ⟨idx, hidx⟩) i = (FastM.s2N2M idx i.val : ℝ) / 10 ^ 7 := by
  unfold FastM.chkS2N2One at hchk
  rcases hrep : FastM.s2GetM idx with ⟨a1, a2, b1, b2⟩
  have hm := s2GetM_mem ⟨idx, hidx⟩; simp only [hrep] at hm hchk
  rcases hmt0 : FastM.t2GetM t0i with ⟨ta0, tb0, tc0, tu0⟩
  rcases hmt1 : FastM.t2GetM t1i with ⟨ta1, tb1, tc1, tu1⟩
  rcases hat0 : FastM.actHPt2 t0g p2 q1 q2 with ⟨tx0, ty0, tz0⟩
  rcases hat1 : FastM.actHPt2 t1g p1 q1 q2 with ⟨tx1, ty1, tz1⟩
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, hmt0, hmt1, hat0, hat1] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ea1, ea2⟩, eb1⟩, eb2⟩, et0p⟩, et1p⟩, ht0⟩, ht1⟩, hc0⟩, hc1⟩, hvals⟩
  subst a1 a2 b1 b2 t0p t1p
  have hsp := mkS2M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.2.1 hm.2.2.2.2.2 (Nat.ne_of_lt hm.2.2.2.1)
  have hnd_s := list_nodup_of_lt hsp.2.1
  have hsi : FastM.s0At i.val ∈ s0Nats := by rw [s0At_eq_s0Nats i]; fin_cases i <;> decide
  have hr0sp := mkR0M_spec hsi
  have hq1m : q1 ∈ FastM.mkS2M p1 p2 q1 q2 := by change q1 ∈ FastM.insertNat q1 _; exact insertNat_mem.mpr (Or.inl rfl)
  have hq2m : q2 ∈ FastM.mkS2M p1 p2 q1 q2 := by
    change q2 ∈ FastM.insertNat q1 (FastM.insertNat q2 _); exact insertNat_mem.mpr (Or.inr (insertNat_mem.mpr (Or.inl rfl)))
  have hp1n : p1 ∉ FastM.mkS2M p1 p2 q1 q2 := fun h => by
    have : modeOfNat p1 ∈ mkS2 p1 p2 q1 q2 := by
      rw [← hsp.1]; simp only [modeOfList, List.mem_toFinset, List.mem_map]; exact ⟨p1, h, rfl⟩
    simp only [mkS2, Finset.mem_insert, Finset.mem_erase] at this
    rcases this with h1 | h2 | ⟨_, hn, _⟩
    · exact s0_out_disj p1 hm.2.1 (modeOfNat_injOn (s0Nats_lt_all p1 hm.2.1) (outNats_lt_all q1 hm.2.2.2.2.1) h1 ▸ hm.2.2.2.2.1)
    · exact s0_out_disj p1 hm.2.1 (modeOfNat_injOn (s0Nats_lt_all p1 hm.2.1) (outNats_lt_all q2 hm.2.2.2.2.2) h2 ▸ hm.2.2.2.2.2)
    · exact hn rfl
  have hp2n : p2 ∉ FastM.mkS2M p1 p2 q1 q2 := fun h => by
    have : modeOfNat p2 ∈ mkS2 p1 p2 q1 q2 := by
      rw [← hsp.1]; simp only [modeOfList, List.mem_toFinset, List.mem_map]; exact ⟨p2, h, rfl⟩
    simp only [mkS2, Finset.mem_insert, Finset.mem_erase] at this
    rcases this with h1 | h2 | ⟨hn, _, _⟩
    · exact s0_out_disj p2 hm.2.2.1 (modeOfNat_injOn (s0Nats_lt_all p2 hm.2.2.1) (outNats_lt_all q1 hm.2.2.2.2.1) h1 ▸ hm.2.2.2.2.1)
    · exact s0_out_disj p2 hm.2.2.1 (modeOfNat_injOn (s0Nats_lt_all p2 hm.2.2.1) (outNats_lt_all q2 hm.2.2.2.2.2) h2 ▸ hm.2.2.2.2.2)
    · exact hn rfl
  have hsd_q : mkS2 p1 p2 q1 q2 \ fermiSea = {modeOfNat q1, modeOfNat q2} := by
    have hm' := mk_HP_mem (H := [p1, p2]) (P := [q1, q2])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.1; exact hm.2.2.1])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.2.2.2.1; exact hm.2.2.2.2.2])
    have := (sdiff_mk_HP _ _ hm'.1 hm'.2).2; rw [← mkS2_eq_union] at this; rw [this]; simp [modeOfList]
  have hsd_p : fermiSea \ mkS2 p1 p2 q1 q2 = {modeOfNat p1, modeOfNat p2} := by
    have hm' := mk_HP_mem (H := [p1, p2]) (P := [q1, q2])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.1; exact hm.2.2.1])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> [exact hm.2.2.2.2.1; exact hm.2.2.2.2.2])
    have := (sdiff_mk_HP _ _ hm'.1 hm'.2).1; rw [← mkS2_eq_union] at this; rw [this]; simp [modeOfList]
  have hqne : modeOfNat q1 ≠ modeOfNat q2 := fun h =>
    Nat.ne_of_lt hm.2.2.2.1 (modeOfNat_injOn (outNats_lt_all q1 hm.2.2.2.2.1) (outNats_lt_all q2 hm.2.2.2.2.2) h)
  have hpne : modeOfNat p1 ≠ modeOfNat p2 := fun h =>
    Nat.ne_of_lt hm.1 (modeOfNat_injOn (s0Nats_lt_all p1 hm.2.1) (s0Nats_lt_all p2 hm.2.2.1) h)
  -- Match `evalPM` for `cols0` and `cols1`
  have hi0 := all_rangeM hc0 i.isLt
  have hi1 := all_rangeM hc1 i.isLt
  rcases hcol0 : cols0.getD i.val (0, 0) with ⟨ip0, gp0⟩
  rcases hcol1 : cols1.getD i.val (0, 0) with ⟨ip1, gp1⟩
  rcases hmp0 : FastM.pGetM ip0 with ⟨pa0, pb0, pc0, pd0, pv0⟩
  rcases hmp1 : FastM.pGetM ip1 with ⟨pa1, pb1, pc1, pd1, pv1⟩
  rcases hap0 : FastM.actHPr1 gp0 p1 p2 q2 with ⟨pu0, pv0', pw0⟩
  rcases hap1 : FastM.actHPr1 gp1 p1 p2 q1 with ⟨pu1, pv1', pw1⟩
  simp only [hcol0, hmp0, hap0, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hi0
  simp only [hcol1, hmp1, hap1, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hi1
  have hp0_eq := evalPM_eq_pFun hr0sp.1 hr0sp.2.1 hr0sp.2.2
    (by rw [modeOfList_eraseNat_mem hnd_s hq1m hsp.2.2, hsp.1]; exact s2_erase_q1 hm.2.1 hm.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2 (Nat.ne_of_lt hm.2.2.2.1))
    (list_erase_sorted hsp.2.1) (list_erase_nodup_lt hnd_s hsp.2.2).2
    hm.2.1 hm.2.2.1 hm.2.2.2.2.2 hi0.1.1.1.1.1 hi0.1.1.1.1.2
    (by simp [hmp0, hap0, hi0.1.1.1.2, hi0.1.1.2, hi0.1.2, hi0.2])
  have hp1_eq := evalPM_eq_pFun hr0sp.1 hr0sp.2.1 hr0sp.2.2
    (by rw [modeOfList_eraseNat_mem hnd_s hq2m hsp.2.2, hsp.1]; exact s2_erase_q2 hm.2.1 hm.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2 (Nat.ne_of_lt hm.2.2.2.1))
    (list_erase_sorted hsp.2.1) (list_erase_nodup_lt hnd_s hsp.2.2).2
    hm.2.1 hm.2.2.1 hm.2.2.2.2.1 hi1.1.1.1.1.1 hi1.1.1.1.1.2
    (by simp [hmp1, hap1, hi1.1.1.1.2, hi1.1.1.2, hi1.1.2, hi1.2])
  have ht0_eq := evalU0M_eq_u0Fun
    (by rw [modeOfList_insertNat, hsp.1]; exact s2_insert_p1 hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1))
    (insertNat_sorted_lt hsp.2.1 hp1n) (insertNat_lt (s0Nats_lt_all p1 hm.2.1) hsp.2.2)
    hm.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2 ht0.1.1.1.1 ht0.1.1.1.2
    (by simp [hmt0, hat0, ht0.1.1.2, ht0.1.2, ht0.2])
  have ht1_eq := evalU0M_eq_u0Fun
    (by rw [modeOfList_insertNat, hsp.1]; exact s2_insert_p2 hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1))
    (insertNat_sorted_lt hsp.2.1 hp2n) (insertNat_lt (s0Nats_lt_all p2 hm.2.2.1) hsp.2.2)
    hm.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2 ht1.1.1.1.1 ht1.1.1.1.2
    (by simp [hmt1, hat1, ht1.1.1.2, ht1.1.2, ht1.2])
  have hvi := intBeq_eq_true (all_rangeM hvals i.isLt)
  simp only [hcol0, hcol1] at hvi
  simp only [s2Rep, hrep]; unfold s2N2Fun
  rw [hsd_q, hsd_p, Finset.sum_pair hqne, Finset.sum_pair hpne]
  rw [← hsp.1, removeSign_modeOfList hnd_s hsp.2.2 (outNats_lt_all q1 hm.2.2.2.2.1),
      removeSign_modeOfList hnd_s hsp.2.2 (outNats_lt_all q2 hm.2.2.2.2.2),
      ← modeOfList_eraseNat_mem hnd_s hq1m hsp.2.2, ← modeOfList_eraseNat_mem hnd_s hq2m hsp.2.2,
      ← modeOfList_insertNat p1, ← modeOfList_insertNat p2,
      removeSign_modeOfList (insertNat_nodup hnd_s hp1n) (insertNat_lt (s0Nats_lt_all p1 hm.2.1) hsp.2.2) (s0Nats_lt_all p1 hm.2.1),
      removeSign_modeOfList (insertNat_nodup hnd_s hp2n) (insertNat_lt (s0Nats_lt_all p2 hm.2.2.1) hsp.2.2) (s0Nats_lt_all p2 hm.2.2.1),
      r0Of_eq_mkR0, ← hr0sp.1]
  simp only [pVal, u0Val, e0R]; rw [← hp0_eq, ← hp1_eq, ← ht0_eq, ← ht1_eq, sgnS0R_eq]
  have hvir : (FastM.sgnS0 i.val : ℝ) *
      (1000 * (FastM.removeSignM (FastM.mkS2M p1 p2 q1 q2) q1 : ℝ) * (FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) (FastM.eraseNat q1 (FastM.mkS2M p1 p2 q1 q2)) i.val p1 p2 q2 ip0 gp0 : ℝ) +
       1000 * (FastM.removeSignM (FastM.mkS2M p1 p2 q1 q2) q2 : ℝ) * (FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) (FastM.eraseNat q2 (FastM.mkS2M p1 p2 q1 q2)) i.val p1 p2 q1 ip1 gp1 : ℝ) -
       ((FastM.removeSignM (FastM.insertNat p1 (FastM.mkS2M p1 p2 q1 q2)) p1 : ℝ) * (FastM.evalU0M (FastM.insertNat p1 (FastM.mkS2M p1 p2 q1 q2)) p2 q1 q2 t0i t0g : ℝ) +
        (FastM.removeSignM (FastM.insertNat p2 (FastM.mkS2M p1 p2 q1 q2)) p2 : ℝ) * (FastM.evalU0M (FastM.insertNat p2 (FastM.mkS2M p1 p2 q1 q2)) p1 q1 q2 t1i t1g : ℝ)) * (FastM.e0At i.val : ℝ)) =
      (FastM.s2N2M idx i.val : ℝ) := by exact_mod_cast hvi
  calc _ = ((FastM.sgnS0 i.val : ℝ) *
        (1000 * (FastM.removeSignM (FastM.mkS2M p1 p2 q1 q2) q1 : ℝ) * (FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) (FastM.eraseNat q1 (FastM.mkS2M p1 p2 q1 q2)) i.val p1 p2 q2 ip0 gp0 : ℝ) +
         1000 * (FastM.removeSignM (FastM.mkS2M p1 p2 q1 q2) q2 : ℝ) * (FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) (FastM.eraseNat q2 (FastM.mkS2M p1 p2 q1 q2)) i.val p1 p2 q1 ip1 gp1 : ℝ) -
         ((FastM.removeSignM (FastM.insertNat p1 (FastM.mkS2M p1 p2 q1 q2)) p1 : ℝ) * (FastM.evalU0M (FastM.insertNat p1 (FastM.mkS2M p1 p2 q1 q2)) p2 q1 q2 t0i t0g : ℝ) +
          (FastM.removeSignM (FastM.insertNat p2 (FastM.mkS2M p1 p2 q1 q2)) p2 : ℝ) * (FastM.evalU0M (FastM.insertNat p2 (FastM.mkS2M p1 p2 q1 q2)) p1 q1 q2 t1i t1g : ℝ)) * (FastM.e0At i.val : ℝ))) / 10 ^ 7 := by ring
    _ = _ := by rw [hvir]

-- 2. `chkR1WOne_sound`
lemma chkR1WOne_sound {rIdx wr : ℕ} (hrIdx : rIdx < 16)
    {nbrs : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))}
    (hchk : FastM.chkR1WOne rIdx wr nbrs = true) :
    let r := r1Rep ⟨rIdx, hrIdx⟩
    ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
      alphaS (insert q r) *
        (∑ p ∈ (insert q r).filter (fun p => ((insert q r).erase p \ fermiSea).card = 1),
          wFun ((insert q r).erase p)) ≤
    (992 / 1000 : ℝ) * wFun r := by
  unfold FastM.chkR1WOne at hchk
  rcases hrep : FastM.r1GetM rIdx with ⟨p1, p2, q0, wtab⟩
  have hm := r1GetM_mem ⟨rIdx, hrIdx⟩; simp only [hrep] at hm hchk
  simp only [Bool.and_eq_true, intBeq_iff, listBeq_iff, Nat.ble_eq] at hchk
  rcases hchk with ⟨⟨⟨hwr, hnmap⟩, hbsum⟩, hnall⟩
  have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
  have hnd_r := list_nodup_of_lt hsp.2.1
  have hrc : (mkR1 p1 p2 q0).card = 6 := by
    have := mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1
    simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.1
  have hwr_eq : wFun (r1Rep ⟨rIdx, hrIdx⟩) = (wr : ℝ) := by
    have := wFun_of_r1 (idx := ⟨rIdx, hrIdx⟩) (g0 := 0) (actS_one _)
    simp only [hrep] at this; rw [this, ← hwr]; norm_cast
  simp only [r1Rep, hrep, ← hsp.1]
  rw [← sum_outAddListM_eq hnd_r hsp.2.2, ← hnmap, List.map_map]
  have hle_each : ∀ nb ∈ nbrs,
      alphaS (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) *
        (∑ p ∈ (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))).filter
          (fun p => ((insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))).erase p \ fermiSea).card = 1),
          wFun ((insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))).erase p)) ≤
      (nb.2.2.2.1 : ℝ) / 10 ^ 6 := by
    rintro ⟨q, ex, den, b, rps⟩ hnb
    have hqm : q ∈ FastM.outAddListM (FastM.mkR1M p1 p2 q0) := hnmap ▸ List.mem_map.mpr ⟨_, hnb, rfl⟩
    have hqi := (mem_outAddListM_iff hnd_r hsp.2.2).mp hqm
    have hqnr : q ∉ FastM.mkR1M p1 p2 q0 := fun h => hqi.2.1 (by simp only [modeOfList, List.mem_toFinset, List.mem_map]; exact ⟨q, h, rfl⟩)
    have hsnd := insertNat_nodup hnd_r hqnr
    have hslt := insertNat_lt hqi.1 hsp.2.2
    have hms : modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) = insert (modeOfNat q) (modeOfList (FastM.mkR1M p1 p2 q0)) :=
      modeOfList_insertNat q _
    have hsc : (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))).card = fermiSea.card := by
      rw [hms, Finset.card_insert_of_notMem hqi.2.1, hsp.1, hrc, fermiSea_card]
    have hslen : (FastM.insertNat q (FastM.mkR1M p1 p2 q0)).length = 7 := by
      rw [← card_modeOfList hsnd hslt, hsc, fermiSea_card]
    have hnc := List.all_eq_true.mp hnall _ hnb
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, listBeq_iff, intBle_iff] at hnc
    rcases hnc with ⟨⟨⟨⟨hex12, hex_eq⟩, hden_eq⟩, ⟨hrps_map, hrps_all⟩⟩, hbineq⟩
    have hex_card : (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) \ fermiSea).card = ex := by
      rw [← exCountM_eq_card hsnd hslt, ← hex_eq]
    have hden_pos : (0 : ℝ) < (den : ℝ) := by
      have hkn : (0 : ℝ) ≤ (kineticEnergy (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) : ℝ) := by
        exact_mod_cast kineticEnergy_nonneg hsc
      rw [← kineticM_modeOfList hsnd hslt hslen] at hkn
      rw [hden_eq]; rcases hex12 with rfl | rfl <;> (push_cast; linarith)
    have halpha : alphaS (insert (modeOfNat q) (modeOfList (FastM.mkR1M p1 p2 q0))) = 150 / (den : ℝ) := by
      rw [← hms, alphaS_eq_150_div hsc, hex_card, ← kineticM_modeOfList hsnd hslt hslen, hden_eq]
      rcases hex12 with rfl | rfl <;> simp
    have hwsum_eq : ∑ p ∈ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))).filter
          (fun p => ((modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))).erase p \ fermiSea).card = 1),
          wFun ((modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))).erase p) =
        ((rps.foldl (fun a (_, h1, h2, pt, ri, gi) => a + FastM.evalWM h1 h2 pt ri gi) 0 : ℤ) : ℝ) := by
      rw [← sum_r1RemListM_eq hsnd hslt, ← hrps_map, List.map_map, foldl_add_int_eq, zero_add]
      symm; apply list_sum_int_cast_map
      rintro ⟨p, h1, h2, pt, ri, gi⟩ hrp
      have hpm : p ∈ FastM.r1RemListM (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) :=
        hrps_map ▸ List.mem_map.mpr ⟨_, hrp, rfl⟩
      have hps : p ∈ FastM.insertNat q (FastM.mkR1M p1 p2 q0) := (mem_r1RemListM_iff hsnd hslt).mp hpm |>.1
      have hrc' := List.all_eq_true.mp hrps_all _ hrp
      rcases hrm : FastM.r1GetM ri with ⟨ra, rb, rc, rwv⟩
      rcases hu : FastM.actHPr1 gi h1 h2 pt with ⟨u1, u2, v⟩
      simp only [hrm, hu, Bool.and_eq_true, Nat.blt_eq, listMem_iff, listBeq_iff, Nat.beq_eq, s0NatsM_eq, outNatsM_eq] at hrc'
      rcases hrc' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhlt, hh1⟩, hh2⟩, hpt⟩, hri⟩, hgi⟩, heq_er⟩, eu1⟩, eu2⟩, ev⟩
      dsimp only [Function.comp]
      rw [← modeOfList_eraseNat_mem hsnd hps hslt, heq_er, (mkR1M_spec hh1 hh2 (Nat.ne_of_lt hhlt) hpt).1]
      exact evalWM_eq_wFun hh1 hh2 hpt hri hgi (by simp [hrm, hu, eu1, eu2, ev])
    rw [halpha, ← hms, hwsum_eq]
    have hbr : (150 : ℝ) * ((rps.foldl (fun a (_, h1, h2, pt, ri, gi) => a + FastM.evalWM h1 h2 pt ri gi) 0 : ℤ) : ℝ) * 10 ^ 6 ≤ (b : ℝ) * (den : ℝ) := by
      exact_mod_cast hbineq
    set ws_sum : ℝ := ((rps.foldl (fun a (_, h1, h2, pt, ri, gi) => a + FastM.evalWM h1 h2 pt ri gi) 0 : ℤ) : ℝ)
    rw [show 150 / (den : ℝ) * ws_sum = (150 * ws_sum) / (den : ℝ) by ring]
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 10 ^ 6)]
    linarith
  have hsum_le : ∀ l : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      (∀ nb ∈ l, alphaS (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) *
        ∑ p ∈ (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))).filter
          (fun p => ((insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))).erase p \ fermiSea).card = 1),
          wFun ((insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))).erase p) ≤
        (nb.2.2.2.1 : ℝ) / 10 ^ 6) →
      (l.map fun nb => alphaS (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) *
        ∑ p ∈ (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))).filter
          (fun p => ((insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))).erase p \ fermiSea).card = 1),
          wFun ((insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))).erase p)).sum ≤
      (l.map fun nb => (nb.2.2.2.1 : ℝ) / 10 ^ 6).sum := fun l => by
    induction l with
    | nil => intro _; simp
    | cons nb rest ih =>
      intro hl; simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hl nb (List.mem_cons_self ..))
        (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
  have hsum_le' := hsum_le nbrs hle_each
  have hb_sum : (nbrs.map fun nb => (nb.2.2.2.1 : ℝ) / 10 ^ 6).sum =
      ((nbrs.foldl (fun a (_, _, _, b, _) => a + b) 0 : ℕ) : ℝ) / 10 ^ 6 := by
    have hgn : ∀ (l : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))) (acc : ℕ),
        l.foldl (fun a (_, _, _, b, _) => a + b) acc = acc + (l.map fun nb => nb.2.2.2.1).sum := fun l => by
      induction l with
      | nil => intro a; simp
      | cons x xs ih => intro a; rcases x with ⟨x1, x2, x3, x4, x5⟩; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    rw [hgn, Nat.zero_add]
    have hdiv : ∀ (l : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))),
        (l.map fun nb => (nb.2.2.2.1 : ℝ) / 10 ^ 6).sum = (((l.map fun nb => nb.2.2.2.1).sum : ℕ) : ℝ) / 10 ^ 6 := fun l => by
      induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]; ring
    exact hdiv nbrs
  have hwr_r : wFun (modeOfList (FastM.mkR1M p1 p2 q0)) = (wr : ℝ) := by
    rw [hsp.1]; simpa [r1Rep, hrep] using hwr_eq
  rw [hwr_r]
  have hb_le : ((nbrs.foldl (fun a (_, _, _, b, _) => a + b) 0 : ℕ) : ℝ) ≤ 992 * (wr : ℝ) * 1000 := by
    exact_mod_cast hbsum
  calc _ ≤ (nbrs.map fun nb => (nb.2.2.2.1 : ℝ) / 10 ^ 6).sum := hsum_le'
    _ = ((nbrs.foldl (fun a (_, _, _, b, _) => a + b) 0 : ℕ) : ℝ) / 10 ^ 6 := hb_sum
    _ ≤ (992 * (wr : ℝ) * 1000) / 10 ^ 6 := div_le_div_of_nonneg_right hb_le (by norm_num)
    _ = (992 / 1000) * (wr : ℝ) := by ring

-- 3. `chkRhoRep_sound` (requires `hs1n1` and `hs2n2` rep lemmas as arguments!)
lemma chkRhoRep_sound {rIdx : ℕ} (hrIdx : rIdx < 16)
    {pWits : List (ℕ × ℕ)} {nbrs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℤ)}
    (hs1_ok : ∀ (idx : Fin 7) (i : Fin 7), s1N1Fun (s1Rep idx) i = (FastM.s1N1M idx.val i.val : ℝ) / 10 ^ 4)
    (hs2_ok : ∀ (idx : Fin 114) (i : Fin 7), s2N2Fun (s2Rep idx) i = (FastM.s2N2M idx.val i.val : ℝ) / 10 ^ 7)
    (hchk : FastM.chkRhoRep rIdx pWits nbrs = true) (i : Fin 7) :
    |rhoTrueFun (r1Rep ⟨rIdx, hrIdx⟩) i - rhoTabVal (r1Rep ⟨rIdx, hrIdx⟩) i| ≤ 16 / 10 ^ 12 := by
  unfold FastM.chkRhoRep at hchk
  rcases hrep : FastM.r1GetM rIdx with ⟨p1, p2, q0, wtab⟩
  have hm := r1GetM_mem ⟨rIdx, hrIdx⟩; simp only [hrep] at hm hchk
  simp only [Bool.and_eq_true, listBeq_iff, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hnmap, hpwlen⟩, hpw_ok⟩, hnall⟩, hmid_all⟩
  have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
  have hnd_r := list_nodup_of_lt hsp.2.1
  have hrc : (mkR1 p1 p2 q0).card = 6 := by
    have := mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1
    simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.1
  have hsi : FastM.s0At i.val ∈ s0Nats := by rw [s0At_eq_s0Nats i]; fin_cases i <;> decide
  have hr0sp := mkR0M_spec hsi
  -- `pv` matches `sgnS0R i * pVal (r0Of i, r1Rep ⟨rIdx, hrIdx⟩) * 10^12`
  have hpi := all_rangeM hpw_ok i.isLt
  rcases hpw : pWits.getD i.val (0, 0) with ⟨ip, gp⟩
  rcases hpm : FastM.pGetM ip with ⟨pa, pb, pc, pd, pv_v⟩
  rcases hau : FastM.actHPr1 gp p1 p2 q0 with ⟨pu1, pu2, pw⟩
  simp only [hpw, hpm, hau, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hpi
  have hpeq := evalPM_eq_pFun hr0sp.1 hr0sp.2.1 hr0sp.2.2 hsp.1 hsp.2.1 hsp.2.2
    hm.2.1 hm.2.2.1 hm.2.2.2.1 hpi.1.1.1.1.1 hpi.1.1.1.1.2
    (by simp [hpm, hau, hpi.1.1.1.2, hpi.1.1.2, hpi.1.2, hpi.2])
  have hpv_eq : ((FastM.sgnS0 i.val * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) (FastM.mkR1M p1 p2 q0) i.val p1 p2 q0 ip gp * 100000000 : ℤ) : ℝ) / 10 ^ 12 =
      sgnS0R i * pVal (r0Of i, mkR1 p1 p2 q0) := by
    push_cast; rw [hpeq, hr0sp.1, hsp.1, ← r0Of_eq_mkR0, ← sgnS0R_eq]; unfold pVal; ring
  -- Each neighbor `qlo / 10^12 ≤ -removeSign s q * alphaS s * nFun s i ≤ (qlo + 1) / 10^12`
  have hnb_bnd : ∀ nb ∈ nbrs,
      ((nb.2.2.2.2.2.getD i.val 0 : ℤ) : ℝ) / 10 ^ 12 ≤
        -(removeSign (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) (modeOfNat nb.1) *
          alphaS (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) *
          (if (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0)) \ fermiSea).card = 1
           then s1N1Fun (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) i
           else s2N2Fun (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) i)) ∧
      -(removeSign (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) (modeOfNat nb.1) *
          alphaS (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) *
          (if (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0)) \ fermiSea).card = 1
           then s1N1Fun (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) i
           else s2N2Fun (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) i)) ≤
        ((nb.2.2.2.2.2.getD i.val 0 + 1 : ℤ) : ℝ) / 10 ^ 12 := by
    rintro ⟨q, ex, si, gs, den, qlos⟩ hnb
    have hqm : q ∈ FastM.outAddListM (FastM.mkR1M p1 p2 q0) := hnmap ▸ List.mem_map.mpr ⟨_, hnb, rfl⟩
    have hqi := (mem_outAddListM_iff hnd_r hsp.2.2).mp hqm
    have hqnr : q ∉ FastM.mkR1M p1 p2 q0 := fun h => hqi.2.1 (by simp only [modeOfList, List.mem_toFinset, List.mem_map]; exact ⟨q, h, rfl⟩)
    have hss := insertNat_sorted_lt hsp.2.1 hqnr
    have hsnd := list_nodup_of_lt hss
    have hslt := insertNat_lt hqi.1 hsp.2.2
    have hms : modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) = insert (modeOfNat q) (modeOfList (FastM.mkR1M p1 p2 q0)) :=
      modeOfList_insertNat q _
    have hsc : (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))).card = fermiSea.card := by
      rw [hms, Finset.card_insert_of_notMem hqi.2.1, hsp.1, hrc, fermiSea_card]
    have hslen : (FastM.insertNat q (FastM.mkR1M p1 p2 q0)).length = 7 := by
      rw [← card_modeOfList hsnd hslt, hsc, fermiSea_card]
    have hnc := List.all_eq_true.mp hnall _ hnb
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hnc
    rcases hnc with ⟨⟨⟨⟨⟨hex12, hex_eq⟩, hden_eq⟩, hokBnd⟩, hgs⟩, hcnbr⟩
    have hex_card : (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) \ fermiSea).card = ex := by
      rw [← exCountM_eq_card hsnd hslt, ← hex_eq]
    have hden_pos : (0 : ℝ) < (den : ℝ) := by
      have hkn : (0 : ℝ) ≤ (kineticEnergy (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) : ℝ) := by
        exact_mod_cast kineticEnergy_nonneg hsc
      rw [← kineticM_modeOfList hsnd hslt hslen] at hkn
      rw [hden_eq]; rcases hex12 with rfl | rfl <;> (push_cast; linarith)
    have halpha : alphaS (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) = 150 / (den : ℝ) := by
      rw [alphaS_eq_150_div hsc, hex_card, ← kineticM_modeOfList hsnd hslt hslen, hden_eq]
      rcases hex12 with rfl | rfl <;> simp
    dsimp only
    rw [← hms, removeSign_modeOfList hsnd hslt hqi.1, halpha, hex_card]
    unfold FastM.chkRhoNbr at hcnbr
    rcases hex12 with rfl | rfl
    · simp only [Nat.blt_eq] at hokBnd
      rcases h1 : FastM.s1GetM si with ⟨sa, sb⟩
      have hq_p12 : q = p1 ∨ q = p2 := by
        by_contra hno; push_neg at hno
        have hq_out : modeOfNat q ∉ fermiSea := by
          intro hf; have hqs0 := (modeOfNat_mem_fermiSea_iff hqi.1).mp hf
          apply hqi.2.1; rw [hsp.1]; simp only [mkR1, Finset.mem_insert, Finset.mem_erase]
          right; exact ⟨fun h => hno.2 (modeOfNat_injOn hqi.1 (s0Nats_lt_all p2 hm.2.2.1) h),
                        fun h => hno.1 (modeOfNat_injOn hqi.1 (s0Nats_lt_all p1 hm.2.1) h), hf⟩
        have hq0_out := (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q0 hm.2.2.2.1)).mpr hm.2.2.2.1
        have hsd : modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) \ fermiSea = {modeOfNat q, modeOfNat q0} := by
          rw [hms, hsp.1]; ext m; simp only [mkR1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | ⟨_, _, hf⟩, hnf⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd hf hnf]
          · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, hq_out⟩; exact ⟨Or.inr (Or.inl rfl), hq0_out⟩]
        have hqq0 : modeOfNat q ≠ modeOfNat q0 := fun he =>
          hqi.2.1 (by rw [hsp.1, he]; exact Finset.mem_insert_self _ _)
        rw [hsd, Finset.card_pair hqq0] at hex_card; omega
      let hp := match Nat.beq q p1 with | true => p2 | false => p1
      have hhp_s0 : hp ∈ s0Nats := by dsimp [hp]; cases Nat.beq q p1 <;> [exact hm.2.1; exact hm.2.2.1]
      have hms1 : modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) = mkS1 hp q0 := by
        rw [hms, hsp.1]; rcases hq_p12 with rfl | rfl
        · have : hp = p2 := by simp [hp, Nat.beq_eq]
          rw [this]; ext m; simp only [mkR1, mkS1, Finset.mem_insert, Finset.mem_erase]
          have h1 := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all q hm.2.1)).mpr hm.2.1
          have hne : modeOfNat q ≠ modeOfNat p2 := fun h => Nat.ne_of_lt hm.1 (modeOfNat_injOn (s0Nats_lt_all q hm.2.1) (s0Nats_lt_all p2 hm.2.2.1) h)
          constructor
          · rintro (rfl | rfl | ⟨h2, _, hf⟩)
            · exact Or.inr ⟨hne, h1⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h2, hf⟩
          · rintro (rfl | ⟨h2, hf⟩)
            · exact Or.inr (Or.inl rfl)
            · by_cases hm1 : m = modeOfNat q
              · exact Or.inl hm1
              · exact Or.inr (Or.inr ⟨h2, hm1, hf⟩)
        · have hne_n : q ≠ p1 := Nat.ne_of_gt hm.1
          have : hp = p1 := by
            dsimp only [hp]; cases hb : Nat.beq q p1
            · rfl
            · exact absurd (Nat.beq_eq.mp hb) hne_n
          rw [this]; ext m; simp only [mkR1, mkS1, Finset.mem_insert, Finset.mem_erase]
          have h2 := (modeOfNat_mem_fermiSea_iff (s0Nats_lt_all q hm.2.2.1)).mpr hm.2.2.1
          have hne : modeOfNat q ≠ modeOfNat p1 := fun h => hne_n (modeOfNat_injOn (s0Nats_lt_all q hm.2.2.1) (s0Nats_lt_all p1 hm.2.1) h)
          constructor
          · rintro (rfl | rfl | ⟨_, h1, hf⟩)
            · exact Or.inr ⟨hne, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, hf⟩
          · rintro (rfl | ⟨h1, hf⟩)
            · exact Or.inr (Or.inl rfl)
            · by_cases hm2 : m = modeOfNat q
              · exact Or.inl hm2
              · exact Or.inr (Or.inr ⟨hm2, h1, hf⟩)
      rcases h2 : FastM.actHPs1 gs hp q0 with ⟨su, sv⟩
      have h2' := h2; dsimp only [hp] at h2'
      simp only [h1, h2', Bool.and_eq_true, Nat.beq_eq] at hcnbr
      have ha : actS ⟨gs, hgs⟩ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) = s1Rep ⟨si, hokBnd⟩ := by
        rw [hms1]; simp only [s1Rep, h1]; have hact := actS_mkS1 ⟨gs, hgs⟩ hhp_s0 hm.2.2.2.1
        have hc1 := hcnbr.1.1; have hc2 := hcnbr.1.2
        rw [h2] at hact; dsimp only at hact
        cases hqp : Nat.beq q p1 <;> simp only [hqp] at h2' hc1 hc2 <;>
          ((try rw [h2'] at hc1 hc2); (try dsimp only at hc1 hc2); rw [hc1, hc2] at hact; exact hact)
      have hn1_eq : s1N1Fun (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i =
          ((FastM.chiM gs * FastM.permSignM gs (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) * FastM.s1N1M si (FastM.ohS0PosM gs i.val) : ℤ) : ℝ) / 10 ^ 4 := by
        have heq := s1N1Fun_equiv ⟨gs, hgs⟩ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i
        rw [ha, hs1_ok ⟨si, hokBnd⟩ (permS0 ⟨gs, hgs⟩ i)] at heq
        have hc := chi_sq ⟨gs, hgs⟩; have hp' := permSign_sq ⟨gs, hgs⟩ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)))
        have hs1 : s1N1Fun (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i =
            chi ⟨gs, hgs⟩ * permSign ⟨gs, hgs⟩ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) *
              ((FastM.s1N1M si (permS0 ⟨gs, hgs⟩ i).val : ℝ) / 10 ^ 4) := by
          set sg := chi ⟨gs, hgs⟩ * permSign ⟨gs, hgs⟩ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)))
          have hsq : sg ^ 2 = 1 := by simp only [sg, mul_pow, hc, hp', one_mul]
          calc s1N1Fun (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i
              = sg ^ 2 * s1N1Fun (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i := by rw [hsq, one_mul]
            _ = sg * (sg * s1N1Fun (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i) := by ring
            _ = sg * ((FastM.s1N1M si (permS0 ⟨gs, hgs⟩ i).val : ℝ) / 10 ^ 4) := by rw [← heq]
        rw [hs1, chi_eq_chiM, permSign_eq_permSignM ⟨gs, hgs⟩ hss hslt]; push_cast
        rw [show (permS0 ⟨gs, hgs⟩ i).val = FastM.ohS0PosM gs i.val from rfl]; ring
      have hbi := all_rangeM hcnbr.2 i.isLt
      simp only [Bool.and_eq_true, intBle_iff] at hbi
      have hl : ((qlos.getD i.val 0 : ℤ) : ℝ) * (den : ℝ) ≤
          -(FastM.removeSignM (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) q : ℝ) * 15000000000 *
          ((FastM.chiM gs * FastM.permSignM gs (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) * FastM.s1N1M si (FastM.ohS0PosM gs i.val) : ℤ) : ℝ) := by
        exact_mod_cast hbi.1
      have hr : -(FastM.removeSignM (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) q : ℝ) * 15000000000 *
          ((FastM.chiM gs * FastM.permSignM gs (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) * FastM.s1N1M si (FastM.ohS0PosM gs i.val) : ℤ) : ℝ) ≤
          ((qlos.getD i.val 0 + 1 : ℤ) : ℝ) * (den : ℝ) := by exact_mod_cast hbi.2
      simp only [ite_true, hn1_eq]
      set rs1 : ℝ := (FastM.removeSignM (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) q : ℝ)
      set sv1 : ℝ := ((FastM.chiM gs * FastM.permSignM gs (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) * FastM.s1N1M si (FastM.ohS0PosM gs i.val) : ℤ) : ℝ)
      constructor
      · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 12)]
        have : -(rs1 * (150 / (den : ℝ)) * (sv1 / 10 ^ 4)) * 10 ^ 12 =
            (-rs1 * 15000000000 * sv1) / (den : ℝ) := by ring
        rw [this, le_div_iff₀ hden_pos]; linarith
      · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 12)]
        have : -(rs1 * (150 / (den : ℝ)) * (sv1 / 10 ^ 4)) * 10 ^ 12 =
            (-rs1 * 15000000000 * sv1) / (den : ℝ) := by ring
        rw [this, div_le_iff₀ hden_pos]; linarith
    · simp only [Nat.blt_eq] at hokBnd
      rcases h1 : FastM.s2GetM si with ⟨sa, sb, sc, sd⟩
      have hq_out : q ∈ outNats := by
        by_contra hno
        have hqs0 := (modeOfNat_mem_fermiSea_iff hqi.1).mp (by
          by_contra hnf; exact hno ((modeOfNat_not_mem_fermiSea_iff hqi.1).mp hnf))
        have hsd : modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) \ fermiSea = {modeOfNat q0} := by
          rw [hms, hsp.1]; ext m; simp only [mkR1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | ⟨_, _, hf⟩, hnf⟩
            · exact absurd ((modeOfNat_mem_fermiSea_iff hqi.1).mpr hqs0) hnf
            · rfl
            · exact absurd hf hnf
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), (modeOfNat_not_mem_fermiSea_iff (outNats_lt_all q0 hm.2.2.2.1)).mpr hm.2.2.2.1⟩
        rw [hsd, Finset.card_singleton] at hex_card; omega
      let vp := match Nat.ble q0 q with | true => (q0, q) | false => (q, q0)
      have hvp_out : vp.1 ∈ outNats ∧ vp.2 ∈ outNats := by dsimp [vp]; cases Nat.ble q0 q <;> [exact ⟨hq_out, hm.2.2.2.1⟩; exact ⟨hm.2.2.2.1, hq_out⟩]
      have hms2 : modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) = mkS2 p1 p2 vp.1 vp.2 := by
        rw [hms, hsp.1]; dsimp [vp]; cases Nat.ble q0 q <;> ext m <;> simp [mkR1, mkS2] <;> tauto
      rcases h2 : FastM.actHPs2 gs p1 p2 vp.1 vp.2 with ⟨su1, su2, sw1, sw2⟩
      have h2' := h2; dsimp only [vp] at h2'
      simp only [h1, h2', Bool.and_eq_true, Nat.beq_eq] at hcnbr
      have ha : actS ⟨gs, hgs⟩ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) = s2Rep ⟨si, hokBnd⟩ := by
        rw [hms2]; simp only [s2Rep, h1]
        have hact := actS_mkS2 ⟨gs, hgs⟩ hm.2.1 hm.2.2.1 hvp_out.1 hvp_out.2
        have hc1 := hcnbr.1.1.1.1; have hc2 := hcnbr.1.1.1.2; have hc3 := hcnbr.1.1.2; have hc4 := hcnbr.1.2
        rw [h2] at hact; dsimp only at hact
        cases hq0q : Nat.ble q0 q <;> simp only [hq0q] at h2' hc1 hc2 hc3 hc4 <;>
          ((try rw [h2'] at hc1 hc2 hc3 hc4); (try dsimp only at hc1 hc2 hc3 hc4); rw [hc1, hc2, hc3, hc4] at hact; exact hact)
      have hn2_eq : s2N2Fun (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i =
          ((FastM.chiM gs * FastM.permSignM gs (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) * FastM.s2N2M si (FastM.ohS0PosM gs i.val) : ℤ) : ℝ) / 10 ^ 7 := by
        have heq := s2N2Fun_equiv ⟨gs, hgs⟩ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i
        rw [ha, hs2_ok ⟨si, hokBnd⟩ (permS0 ⟨gs, hgs⟩ i)] at heq
        have hc := chi_sq ⟨gs, hgs⟩; have hp' := permSign_sq ⟨gs, hgs⟩ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)))
        have hs2 : s2N2Fun (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i =
            chi ⟨gs, hgs⟩ * permSign ⟨gs, hgs⟩ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) *
              ((FastM.s2N2M si (permS0 ⟨gs, hgs⟩ i).val : ℝ) / 10 ^ 7) := by
          set sg := chi ⟨gs, hgs⟩ * permSign ⟨gs, hgs⟩ (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0)))
          have hsq : sg ^ 2 = 1 := by simp only [sg, mul_pow, hc, hp', one_mul]
          calc s2N2Fun (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i
              = sg ^ 2 * s2N2Fun (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i := by rw [hsq, one_mul]
            _ = sg * (sg * s2N2Fun (modeOfList (FastM.insertNat q (FastM.mkR1M p1 p2 q0))) i) := by ring
            _ = sg * ((FastM.s2N2M si (permS0 ⟨gs, hgs⟩ i).val : ℝ) / 10 ^ 7) := by rw [← heq]
        rw [hs2, chi_eq_chiM, permSign_eq_permSignM ⟨gs, hgs⟩ hss hslt]; push_cast
        rw [show (permS0 ⟨gs, hgs⟩ i).val = FastM.ohS0PosM gs i.val from rfl]; ring
      have hbi := all_rangeM hcnbr.2 i.isLt
      simp only [Bool.and_eq_true, intBle_iff] at hbi
      have hl : ((qlos.getD i.val 0 : ℤ) : ℝ) * (den : ℝ) ≤
          -(FastM.removeSignM (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) q : ℝ) * 15000000 *
          ((FastM.chiM gs * FastM.permSignM gs (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) * FastM.s2N2M si (FastM.ohS0PosM gs i.val) : ℤ) : ℝ) := by
        exact_mod_cast hbi.1
      have hr : -(FastM.removeSignM (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) q : ℝ) * 15000000 *
          ((FastM.chiM gs * FastM.permSignM gs (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) * FastM.s2N2M si (FastM.ohS0PosM gs i.val) : ℤ) : ℝ) ≤
          ((qlos.getD i.val 0 + 1 : ℤ) : ℝ) * (den : ℝ) := by exact_mod_cast hbi.2
      simp only [show (2 : ℕ) ≠ 1 by omega, ite_false, hn2_eq]
      set rs2 : ℝ := (FastM.removeSignM (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) q : ℝ)
      set sv2 : ℝ := ((FastM.chiM gs * FastM.permSignM gs (FastM.insertNat q (FastM.mkR1M p1 p2 q0)) * FastM.s2N2M si (FastM.ohS0PosM gs i.val) : ℤ) : ℝ)
      constructor
      · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 12)]
        have : -(rs2 * (150 / (den : ℝ)) * (sv2 / 10 ^ 7)) * 10 ^ 12 =
            (-rs2 * 15000000 * sv2) / (den : ℝ) := by ring
        rw [this, le_div_iff₀ hden_pos]; linarith
      · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 12)]
        have : -(rs2 * (150 / (den : ℝ)) * (sv2 / 10 ^ 7)) * 10 ^ 12 =
            (-rs2 * 15000000 * sv2) / (den : ℝ) := by ring
        rw [this, div_le_iff₀ hden_pos]; linarith
  -- Sum over `nbrs`!
  have hmid := all_rangeM hmid_all i.isLt
  simp only [hpw, Bool.and_eq_true, intBle_iff] at hmid
  have hfold_lo : ∀ (l : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℤ)) (acc : ℤ),
      l.foldl (fun a (_, _, _, _, _, qs) => a + qs.getD i.val 0) acc = acc + (l.map fun nb => nb.2.2.2.2.2.getD i.val 0).sum := fun l => by
    induction l with | nil => intro a; simp | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  have hfold_hi : ∀ (l : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℤ)) (acc : ℤ),
      l.foldl (fun a (_, _, _, _, _, qs) => a + qs.getD i.val 0 + 1) acc = acc + (l.map fun nb => nb.2.2.2.2.2.getD i.val 0 + 1).sum := fun l => by
    induction l with | nil => intro a; simp | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [hfold_lo] at hmid; rw [hfold_hi] at hmid
  have hlist_bnd : ∀ (l : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℤ)),
      (∀ nb ∈ l, nb ∈ nbrs) →
      ((l.map fun nb => nb.2.2.2.2.2.getD i.val 0).sum : ℝ) / 10 ^ 12 ≤
        (l.map fun nb => -(removeSign (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) (modeOfNat nb.1) *
          alphaS (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) *
          (if (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0)) \ fermiSea).card = 1
           then s1N1Fun (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) i
           else s2N2Fun (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) i))).sum ∧
      (l.map fun nb => -(removeSign (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) (modeOfNat nb.1) *
          alphaS (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) *
          (if (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0)) \ fermiSea).card = 1
           then s1N1Fun (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) i
           else s2N2Fun (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) i))).sum ≤
        ((l.map fun nb => nb.2.2.2.2.2.getD i.val 0 + (1 : ℤ)).sum : ℝ) / 10 ^ 12 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hsub; have hx := hnb_bnd x (hsub x (List.mem_cons_self ..))
      have hi := ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_one] at hx ⊢
      constructor
      · rw [add_div]; linarith
      · rw [add_div]; linarith
  have hlb := hlist_bnd nbrs (fun _ h => h)
  have hrt : rhoTrueFun (r1Rep ⟨rIdx, hrIdx⟩) i =
      sgnS0R i * pVal (r0Of i, mkR1 p1 p2 q0) +
      (nbrs.map fun nb => -(removeSign (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) (modeOfNat nb.1) *
          alphaS (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) *
          (if (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0)) \ fermiSea).card = 1
           then s1N1Fun (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) i
           else s2N2Fun (insert (modeOfNat nb.1) (modeOfList (FastM.mkR1M p1 p2 q0))) i))).sum := by
    simp only [r1Rep, hrep]; unfold rhoTrueFun
    rw [← hsp.1, ← sum_outAddListM_eq hnd_r hsp.2.2, ← hnmap, List.map_map]
    simp only [Function.comp_def]
    have hneg : ∀ (l : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℤ)) (f : _ → ℝ), (l.map fun x => -f x).sum = -(l.map f).sum := fun l f => by
      induction l with | nil => simp | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hneg]; simp only [hsp.1]; ring
  have htab : rhoTabVal (r1Rep ⟨rIdx, hrIdx⟩) i = (FastM.rhoGetM rIdx i.val : ℝ) / 10 ^ 12 := by
    unfold rhoTabVal; rw [rhoTabFun_of_r1]
  have hm1 : (FastM.rhoGetM rIdx i.val : ℝ) - 16 ≤
      ((FastM.sgnS0 i.val * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) (FastM.mkR1M p1 p2 q0) i.val p1 p2 q0 ip gp * 100000000 : ℤ) : ℝ) +
      ((nbrs.map fun nb => nb.2.2.2.2.2.getD i.val 0).sum : ℝ) := by
    have h1 := (Int.cast_le (R := ℝ)).mpr hmid.1
    simp only [Int.cast_sub, Int.cast_add, Int.cast_list_sum, List.map_map, Function.comp_def] at h1 ⊢
    norm_num at h1 ⊢; exact h1
  have hm2 : ((FastM.sgnS0 i.val * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) (FastM.mkR1M p1 p2 q0) i.val p1 p2 q0 ip gp * 100000000 : ℤ) : ℝ) +
      ((nbrs.map fun nb => nb.2.2.2.2.2.getD i.val 0 + (1 : ℤ)).sum : ℝ) ≤
      (FastM.rhoGetM rIdx i.val : ℝ) + 16 := by
    have h2 := (Int.cast_le (R := ℝ)).mpr hmid.2
    simp only [Int.cast_add, Int.cast_ofNat, Int.cast_list_sum, List.map_map, Function.comp_def] at h2 ⊢; exact h2
  rw [hrt, htab, ← hpv_eq, abs_le]
  constructor <;> linarith [hlb.1, hlb.2]

-- 4. `fiveInv` helpers & `foldl_add5_eq`
lemma fiveInvOf_smul_sign {s : ℝ} (hs : s ^ 2 = 1) (v : Fin 7 → ℝ) :
    fiveInvOf (fun i => s * v i) = fiveInvOf v := by
  unfold fiveInvOf; simp only [Prod.mk.injEq]
  refine ⟨by ring_nf; rw [hs]; ring, by ring_nf; rw [hs]; ring, by ring_nf; rw [hs]; ring,
          by ring_nf; rw [hs]; ring, by ring_nf; rw [hs]; ring⟩

lemma fiveInvQuad_smul_scale (c : ℝ) (fv : ℝ × ℝ × ℝ × ℝ × ℝ) (φ : Fin 7 → ℝ) :
    fiveInvQuad (c * fv.1, c * fv.2.1, c * fv.2.2.1, c * fv.2.2.2.1, c * fv.2.2.2.2) φ =
    c * fiveInvQuad fv φ := by
  rcases fv with ⟨a, b, d, e, f⟩; unfold fiveInvQuad; ring

lemma fiveInvQuad_add (f1 f2 : ℝ × ℝ × ℝ × ℝ × ℝ) (φ : Fin 7 → ℝ) :
    fiveInvQuad (f1.1 + f2.1, f1.2.1 + f2.2.1, f1.2.2.1 + f2.2.2.1, f1.2.2.2.1 + f2.2.2.2.1, f1.2.2.2.2 + f2.2.2.2.2) φ =
    fiveInvQuad f1 φ + fiveInvQuad f2 φ := by
  rcases f1 with ⟨a1, b1, d1, e1, f1⟩; rcases f2 with ⟨a2, b2, d2, e2, f2⟩; unfold fiveInvQuad; ring

lemma fiveInvQuad_zero (φ : Fin 7 → ℝ) : fiveInvQuad (0, 0, 0, 0, 0) φ = 0 := by
  unfold fiveInvQuad; ring

lemma fiveInvOf_eq_raw_R (v : Fin 7 → ℤ) (s : ℝ) :
    let raw := FastM.fiveInvRaw (fun i => if h : i < 7 then v ⟨i, h⟩ else 0)
    True := trivial

def fiveInvRawZ (v : ℕ → ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ := FastM.fiveInvRaw v

lemma fvToR_fiveInvRaw (v : ℕ → ℤ) :
    fvToR (FastM.fiveInvRaw v) = fiveInvOf (fun i : Fin 7 => (v i.val : ℝ)) := by
  unfold fvToR FastM.fiveInvRaw fiveInvOf
  simp only [Prod.mk.injEq, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show ((3 : Fin 7) : ℕ) = 3 from rfl, show ((4 : Fin 7) : ℕ) = 4 from rfl,
    show ((5 : Fin 7) : ℕ) = 5 from rfl, show ((6 : Fin 7) : ℕ) = 6 from rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (push_cast; ring)

lemma fvToR_add5 (sz : ℕ) (acc fv : ℤ × ℤ × ℤ × ℤ × ℤ) (φ : Fin 7 → ℝ) :
    fiveInvQuad (fvToR (FastM.add5 sz acc fv)) φ =
    fiveInvQuad (fvToR acc) φ + (sz : ℝ) * fiveInvQuad (fvToR fv) φ := by
  unfold FastM.add5 fvToR fiveInvQuad; simp only [Int.ofNat_eq_natCast]; push_cast; ring

lemma foldl_add5_quad (l : List ℕ) (f : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ) (sz : ℕ → ℕ) (acc : ℤ × ℤ × ℤ × ℤ × ℤ) (φ : Fin 7 → ℝ) :
    fiveInvQuad (fvToR (l.foldl (fun a i => FastM.add5 (sz i) a (f i)) acc)) φ =
    fiveInvQuad (fvToR acc) φ + (l.map fun i => (sz i : ℝ) * fiveInvQuad (fvToR (f i)) φ).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, fvToR_add5]; ring

lemma foldl_add5_cond_quad (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ) (sz : ℕ → ℕ)
    (acc : ℤ × ℤ × ℤ × ℤ × ℤ) (φ : Fin 7 → ℝ) :
    fiveInvQuad (fvToR (l.foldl (fun a i => match p i with | true => FastM.add5 (sz i) a (f i) | false => a) acc)) φ =
    fiveInvQuad (fvToR acc) φ + (l.map fun i => if p i = true then (sz i : ℝ) * fiveInvQuad (fvToR (f i)) φ else 0).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ite_false, zero_add]; exact ih acc
    · simp only [ite_true, ih, fvToR_add5]; ring

lemma eq5_eq_true {a b : ℤ × ℤ × ℤ × ℤ × ℤ} (h : FastM.eq5 a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
  unfold FastM.eq5 at h; simp only [Bool.and_eq_true, intBeq_iff] at h
  exact Prod.ext h.1.1.1.1 (Prod.ext h.1.1.1.2 (Prod.ext h.1.1.2 (Prod.ext h.1.2 h.2)))

lemma fiveInvOf_scale (c : ℝ) (v : Fin 7 → ℝ) :
    fiveInvQuad (fiveInvOf (fun i => v i / c)) φ = fiveInvQuad (fiveInvOf v) φ / c ^ 2 := by
  unfold fiveInvOf fiveInvQuad; ring

-- 5. Complete `rayleigh_bounds_2`!
set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 16384 in
lemma Q1_eta_lower (η : Finset Mode → ℝ)
    (hw_ok : ∀ r ∈ Rsector 1,
      ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
        alphaS (insert q r) *
          (∑ p ∈ (insert q r).filter (fun p => ((insert q r).erase p \ fermiSea).card = 1),
            wFun ((insert q r).erase p)) ≤ (992 / 1000 : ℝ) * wFun r) :
    ∑ s ∈ S1set ∪ S2set, alphaS s *
      (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), removeSign s p * η (s.erase p)) ^ 2 ≤
    (992 / 1000 : ℝ) * ∑ r ∈ Rsector 1, η r ^ 2 := by
  have hcs : ∀ s ∈ S1set ∪ S2set,
      (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), removeSign s p * η (s.erase p)) ^ 2 ≤
      (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), η (s.erase p) ^ 2 / wFun (s.erase p)) *
      (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), wFun (s.erase p)) := by
    intro s hs
    have hsc : s.card = 7 := by
      rcases Finset.mem_union.mp hs with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.1
      · exact (Finset.mem_filter.mp h2).2.1
    have hwp : ∀ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), 0 < wFun (s.erase p) := by
      intro p hp; have hf := Finset.mem_filter.mp hp
      have hm : s.erase p ∈ Rsector 1 := by
        simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [Finset.card_erase_of_mem hf.1, hsc], hf.2⟩
      linarith [wFun_ge_one hm]
    have hrew : ∀ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1),
        removeSign s p * η (s.erase p) =
        (removeSign s p * η (s.erase p) / Real.sqrt (wFun (s.erase p))) * Real.sqrt (wFun (s.erase p)) := by
      intro p hp; have hne : Real.sqrt (wFun (s.erase p)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hwp p hp))
      field_simp [hne]
    rw [Finset.sum_congr rfl hrew]
    calc _ ≤ (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), (removeSign s p * η (s.erase p) / Real.sqrt (wFun (s.erase p))) ^ 2) *
             (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), Real.sqrt (wFun (s.erase p)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by
          congr 1
          · apply Finset.sum_congr rfl; intro p hp
            rw [div_pow, mul_pow, removeSign_sq, one_mul, Real.sq_sqrt (hwp p hp).le]
          · apply Finset.sum_congr rfl; intro p hp; exact Real.sq_sqrt (hwp p hp).le
  have hstep1 : ∑ s ∈ S1set ∪ S2set, alphaS s *
        (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), removeSign s p * η (s.erase p)) ^ 2 ≤
      ∑ s ∈ S1set ∪ S2set, alphaS s *
        (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), wFun (s.erase p)) *
        (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), η (s.erase p) ^ 2 / wFun (s.erase p)) := by
    apply Finset.sum_le_sum; intro s hs
    have hsc : s.card = fermiSea.card := by
      rw [fermiSea_card]; rcases Finset.mem_union.mp hs with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.1
      · exact (Finset.mem_filter.mp h2).2.1
    calc _ ≤ alphaS s * ((∑ p ∈ s.filter _, η (s.erase p) ^ 2 / wFun (s.erase p)) * (∑ p ∈ s.filter _, wFun (s.erase p))) :=
          mul_le_mul_of_nonneg_left (hcs s hs) (alphaS_pos hsc).le
      _ = _ := by ring
  -- Swap sums over `(s, r)`!
  have hswap : ∑ s ∈ S1set ∪ S2set, alphaS s *
        (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), wFun (s.erase p)) *
        (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), η (s.erase p) ^ 2 / wFun (s.erase p)) =
      ∑ r ∈ Rsector 1, (η r ^ 2 / wFun r) *
        ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
          alphaS (insert q r) *
            (∑ p ∈ (insert q r).filter (fun p => ((insert q r).erase p \ fermiSea).card = 1), wFun ((insert q r).erase p)) := by
    simp_rw [Finset.mul_sum]
    have h1 : ∀ (F : Finset Mode → ℝ),
        ∑ s ∈ S1set ∪ S2set, ∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), F s * (η (s.erase p) ^ 2 / wFun (s.erase p)) =
        ∑ r ∈ Rsector 1, ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
          F (insert q r) * (η r ^ 2 / wFun r) := by
      intro F
      rw [Finset.sum_sigma', Finset.sum_sigma']
      apply Finset.sum_bij (fun ⟨s, p⟩ _ => ⟨s.erase p, p⟩)
      · rintro ⟨s, p⟩ hsp
        simp only [Finset.mem_sigma, Finset.mem_union, S1set, S2set, Finset.mem_filter, Finset.mem_univ, true_and, Rsector] at hsp ⊢
        have hsc : s.card = 7 := hsp.1.elim And.left And.left
        have hle : (s \ fermiSea).card ≤ 2 := by rcases hsp.1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        exact ⟨⟨by rw [Finset.card_erase_of_mem hsp.2.1, hsc], hsp.2.2⟩, Finset.notMem_erase p s,
               by rwa [Finset.insert_erase hsp.2.1]⟩
      · rintro ⟨s1, p1⟩ h1 ⟨s2, p2⟩ h2 heq
        simp only [Finset.mem_sigma, Finset.mem_filter] at h1 h2
        rcases Sigma.mk.inj heq with ⟨he1, he2⟩
        have hp : p1 = p2 := eq_of_heq he2; subst hp
        have hs : s1 = s2 := by
          have := congrArg (insert p1) he1
          rwa [Finset.insert_erase h1.2.1, Finset.insert_erase h2.2.1] at this
        exact Sigma.ext hs HEq.rfl
      · rintro ⟨r, q⟩ hrq
        simp only [Finset.mem_sigma, Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hrq
        have hsc : (insert q r).card = 7 := by rw [Finset.card_insert_of_notMem hrq.2.1, hrq.1.1]
        have hge : 1 ≤ (insert q r \ fermiSea).card := by
          rw [← hrq.1.2]
          exact Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_insert q r) le_rfl)
        refine ⟨⟨insert q r, q⟩, ?_, by simp [Finset.erase_insert hrq.2.1]⟩
        simp only [Finset.mem_sigma, Finset.mem_union, S1set, S2set, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, Finset.mem_insert_self q r, by rw [Finset.erase_insert hrq.2.1]; exact hrq.1.2⟩
      · rintro ⟨s, p⟩ hsp; simp only [Finset.mem_sigma, Finset.mem_filter] at hsp
        rw [Finset.insert_erase hsp.2.1]
    have hstep_rw : ∑ s ∈ S1set ∪ S2set,
          ∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1),
            (∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), alphaS s * wFun (s.erase p)) *
              (η (s.erase p) ^ 2 / wFun (s.erase p)) =
        ∑ s ∈ S1set ∪ S2set,
          ∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1),
            (alphaS s * ∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), wFun (s.erase p)) *
              (η (s.erase p) ^ 2 / wFun (s.erase p)) := by
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro p _
      rw [← Finset.mul_sum]
    rw [hstep_rw, h1 (fun s => alphaS s * ∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), wFun (s.erase p))]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _; ring
  calc _ ≤ _ := hstep1
    _ = _ := hswap
    _ ≤ ∑ r ∈ Rsector 1, (η r ^ 2 / wFun r) * ((992 / 1000 : ℝ) * wFun r) :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hw_ok r hr) (div_nonneg (sq_nonneg _) (by linarith [wFun_ge_one hr]))
    _ = (992 / 1000 : ℝ) * ∑ r ∈ Rsector 1, η r ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r hr
        have hne : wFun r ≠ 0 := by linarith [wFun_ge_one hr]
        field_simp [hne]

-- Wait: drop the unused `hrew_l` block above cleanly in the next step!

end Sector2FinishB


/-! ### Section 4C (Unpack): Pure `And` projections from `FastM` `by rfl` theorems -/

section Sector2Unpack

def v2SumsN2 : ℤ := 25004393
def v2SumsKE : ℤ := 20667864
def v2SumsS2n : ℤ := 109572
def v2SumsP0 : ℤ := 465380023
def v2SumsP1 : ℤ := 14066424
def v2SumsBy : ℤ := 702624

lemma s1N1Fun_of_rep (idx : Fin 7) (i : Fin 7) :
    s1N1Fun (s1Rep idx) i = (FastM.s1N1M idx.val i.val : ℝ) / 10 ^ 4 := by
  have h := t_checkS1N1; unfold FastM.checkS1N1 at h; simp only [Bool.and_eq_true] at h
  fin_cases idx
  · exact (chkS1N1One_sound (by omega : 0 < 7) h.1.1.1.1.1.1 i).trans (by congr 1; norm_cast; fin_cases i <;> rfl)
  · exact (chkS1N1One_sound (by omega : 1 < 7) h.1.1.1.1.1.2 i).trans (by congr 1; norm_cast; fin_cases i <;> rfl)
  · exact (chkS1N1One_sound (by omega : 2 < 7) h.1.1.1.1.2 i).trans (by congr 1; norm_cast; fin_cases i <;> rfl)
  · exact (chkS1N1One_sound (by omega : 3 < 7) h.1.1.1.2 i).trans (by congr 1; norm_cast; fin_cases i <;> rfl)
  · exact (chkS1N1One_sound (by omega : 4 < 7) h.1.1.2 i).trans (by congr 1; norm_cast; fin_cases i <;> rfl)
  · exact (chkS1N1One_sound (by omega : 5 < 7) h.1.2 i).trans (by congr 1; norm_cast; fin_cases i <;> rfl)
  · exact (chkS1N1One_sound (by omega : 6 < 7) h.2 i).trans (by congr 1; norm_cast; fin_cases i <;> rfl)
lemma s2N2_a_ok (j : Fin 38) (i : Fin 7) :
    s2N2Fun (s2Rep ⟨0 + j.val, by omega⟩) i = (FastM.s2N2M (0 + j.val) i.val : ℝ) / 10 ^ 7 := by
  have h := t_checkS2N2_a; unfold FastM.checkS2N2_a at h; simp only [Bool.and_eq_true] at h
  fin_cases j
  · exact chkS2N2One_sound (by omega : 0 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 i
  · exact chkS2N2One_sound (by omega : 1 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 2 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 3 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 4 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 5 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 6 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 7 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 8 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 9 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 10 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 11 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 12 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 13 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 14 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 15 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 16 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 17 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 18 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 19 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 20 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 21 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 22 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 23 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 24 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 25 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 26 < 114) h.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 27 < 114) h.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 28 < 114) h.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 29 < 114) h.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 30 < 114) h.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 31 < 114) h.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 32 < 114) h.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 33 < 114) h.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 34 < 114) h.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 35 < 114) h.1.1.2 i
  · exact chkS2N2One_sound (by omega : 36 < 114) h.1.2 i
  · exact chkS2N2One_sound (by omega : 37 < 114) h.2 i
lemma s2N2_b_ok (j : Fin 38) (i : Fin 7) :
    s2N2Fun (s2Rep ⟨38 + j.val, by omega⟩) i = (FastM.s2N2M (38 + j.val) i.val : ℝ) / 10 ^ 7 := by
  have h := t_checkS2N2_b; unfold FastM.checkS2N2_b at h; simp only [Bool.and_eq_true] at h
  fin_cases j
  · exact chkS2N2One_sound (by omega : 38 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 i
  · exact chkS2N2One_sound (by omega : 39 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 40 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 41 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 42 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 43 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 44 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 45 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 46 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 47 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 48 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 49 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 50 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 51 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 52 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 53 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 54 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 55 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 56 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 57 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 58 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 59 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 60 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 61 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 62 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 63 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 64 < 114) h.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 65 < 114) h.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 66 < 114) h.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 67 < 114) h.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 68 < 114) h.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 69 < 114) h.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 70 < 114) h.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 71 < 114) h.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 72 < 114) h.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 73 < 114) h.1.1.2 i
  · exact chkS2N2One_sound (by omega : 74 < 114) h.1.2 i
  · exact chkS2N2One_sound (by omega : 75 < 114) h.2 i
lemma s2N2_c_ok (j : Fin 38) (i : Fin 7) :
    s2N2Fun (s2Rep ⟨76 + j.val, by omega⟩) i = (FastM.s2N2M (76 + j.val) i.val : ℝ) / 10 ^ 7 := by
  have h := t_checkS2N2_c; unfold FastM.checkS2N2_c at h; simp only [Bool.and_eq_true] at h
  fin_cases j
  · exact chkS2N2One_sound (by omega : 76 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 i
  · exact chkS2N2One_sound (by omega : 77 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 78 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 79 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 80 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 81 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 82 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 83 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 84 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 85 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 86 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 87 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 88 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 89 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 90 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 91 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 92 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 93 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 94 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 95 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 96 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 97 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 98 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 99 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 100 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 101 < 114) h.1.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 102 < 114) h.1.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 103 < 114) h.1.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 104 < 114) h.1.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 105 < 114) h.1.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 106 < 114) h.1.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 107 < 114) h.1.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 108 < 114) h.1.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 109 < 114) h.1.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 110 < 114) h.1.1.1.2 i
  · exact chkS2N2One_sound (by omega : 111 < 114) h.1.1.2 i
  · exact chkS2N2One_sound (by omega : 112 < 114) h.1.2 i
  · exact chkS2N2One_sound (by omega : 113 < 114) h.2 i
lemma s2N2Fun_of_rep (idx : Fin 114) (i : Fin 7) :
    s2N2Fun (s2Rep idx) i = (FastM.s2N2M idx.val i.val : ℝ) / 10 ^ 7 := by
  by_cases h1 : idx.val < 38
  · have := s2N2_a_ok ⟨idx.val, h1⟩ i; simpa using this
  · by_cases h2 : idx.val < 76
    · have := s2N2_b_ok ⟨idx.val - 38, by omega⟩ i
      simpa [show 38 + (idx.val - 38) = idx.val by omega] using this
    · have := s2N2_c_ok ⟨idx.val - 76, by omega⟩ i
      simpa [show 76 + (idx.val - 76) = idx.val by omega] using this
lemma r1W_of_rep (idx : Fin 16) :
    let r := r1Rep idx
    ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
      alphaS (insert q r) * (∑ p ∈ (insert q r).filter (fun p => ((insert q r).erase p \ fermiSea).card = 1), wFun ((insert q r).erase p)) ≤
    (992 / 1000 : ℝ) * wFun r := by
  have h := t_checkR1W; unfold FastM.checkR1W at h; simp only [Bool.and_eq_true] at h
  fin_cases idx
  · exact chkR1WOne_sound (by omega : 0 < 16) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact chkR1WOne_sound (by omega : 1 < 16) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 2 < 16) h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 3 < 16) h.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 4 < 16) h.1.1.1.1.1.1.1.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 5 < 16) h.1.1.1.1.1.1.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 6 < 16) h.1.1.1.1.1.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 7 < 16) h.1.1.1.1.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 8 < 16) h.1.1.1.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 9 < 16) h.1.1.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 10 < 16) h.1.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 11 < 16) h.1.1.1.1.2
  · exact chkR1WOne_sound (by omega : 12 < 16) h.1.1.1.2
  · exact chkR1WOne_sound (by omega : 13 < 16) h.1.1.2
  · exact chkR1WOne_sound (by omega : 14 < 16) h.1.2
  · exact chkR1WOne_sound (by omega : 15 < 16) h.2
lemma rho_err_c0 (j : Fin 4) (i : Fin 7) :
    |rhoTrueFun (r1Rep ⟨0 + j.val, by omega⟩) i - rhoTabVal (r1Rep ⟨0 + j.val, by omega⟩) i| ≤ 16 / 10 ^ 12 := by
  have h := t_checkRho_0; unfold FastM.checkRho_0 at h; simp only [Bool.and_eq_true] at h
  fin_cases j
  · exact chkRhoRep_sound (by omega : 0 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.1.1 i
  · exact chkRhoRep_sound (by omega : 1 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.1.2 i
  · exact chkRhoRep_sound (by omega : 2 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.2 i
  · exact chkRhoRep_sound (by omega : 3 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.2 i
lemma rho_err_c1 (j : Fin 4) (i : Fin 7) :
    |rhoTrueFun (r1Rep ⟨4 + j.val, by omega⟩) i - rhoTabVal (r1Rep ⟨4 + j.val, by omega⟩) i| ≤ 16 / 10 ^ 12 := by
  have h := t_checkRho_1; unfold FastM.checkRho_1 at h; simp only [Bool.and_eq_true] at h
  fin_cases j
  · exact chkRhoRep_sound (by omega : 4 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.1.1 i
  · exact chkRhoRep_sound (by omega : 5 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.1.2 i
  · exact chkRhoRep_sound (by omega : 6 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.2 i
  · exact chkRhoRep_sound (by omega : 7 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.2 i
lemma rho_err_c2 (j : Fin 4) (i : Fin 7) :
    |rhoTrueFun (r1Rep ⟨8 + j.val, by omega⟩) i - rhoTabVal (r1Rep ⟨8 + j.val, by omega⟩) i| ≤ 16 / 10 ^ 12 := by
  have h := t_checkRho_2; unfold FastM.checkRho_2 at h; simp only [Bool.and_eq_true] at h
  fin_cases j
  · exact chkRhoRep_sound (by omega : 8 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.1.1 i
  · exact chkRhoRep_sound (by omega : 9 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.1.2 i
  · exact chkRhoRep_sound (by omega : 10 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.2 i
  · exact chkRhoRep_sound (by omega : 11 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.2 i
lemma rho_err_c3 (j : Fin 4) (i : Fin 7) :
    |rhoTrueFun (r1Rep ⟨12 + j.val, by omega⟩) i - rhoTabVal (r1Rep ⟨12 + j.val, by omega⟩) i| ≤ 16 / 10 ^ 12 := by
  have h := t_checkRho_3; unfold FastM.checkRho_3 at h; simp only [Bool.and_eq_true] at h
  fin_cases j
  · exact chkRhoRep_sound (by omega : 12 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.1.1 i
  · exact chkRhoRep_sound (by omega : 13 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.1.2 i
  · exact chkRhoRep_sound (by omega : 14 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.1.2 i
  · exact chkRhoRep_sound (by omega : 15 < 16) s1N1Fun_of_rep s2N2Fun_of_rep h.2 i
lemma rho_err_rep (idx : Fin 16) (i : Fin 7) :
    |rhoTrueFun (r1Rep idx) i - rhoTabVal (r1Rep idx) i| ≤ 16 / 10 ^ 12 := by
  by_cases h0 : idx.val < 4
  · simpa using rho_err_c0 ⟨idx.val, h0⟩ i
  · by_cases h1 : idx.val < 8
    · simpa [show 4 + (idx.val - 4) = idx.val by omega] using rho_err_c1 ⟨idx.val - 4, by omega⟩ i
    · by_cases h2 : idx.val < 12
      · simpa [show 8 + (idx.val - 8) = idx.val by omega] using rho_err_c2 ⟨idx.val - 8, by omega⟩ i
      · simpa [show 12 + (idx.val - 12) = idx.val by omega] using rho_err_c3 ⟨idx.val - 12, by omega⟩ i
lemma r0V2_of_rep (idx : Fin 2) :
    annihilate (fun S : Truncation 2 => v2Fun S.val) (r0Rep idx) = (FastM.r0V2ValM idx.val : ℝ) := by
  have h := t_checkR0V2; unfold FastM.checkR0V2 at h; simp only [Bool.and_eq_true] at h
  fin_cases idx
  · have hm := r0GetM_mem ⟨0, by omega⟩; have hsp := mkR0M_spec hm
    have hrc : (modeOfList (FastM.mkR0M (FastM.r0GetM 0))).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR0_mem_R0 hm)).2.1
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc h.1
    rw [hsp.1] at hk; exact hk
  · have hm := r0GetM_mem ⟨1, by omega⟩; have hsp := mkR0M_spec hm
    have hrc : (modeOfList (FastM.mkR0M (FastM.r0GetM 1))).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR0_mem_R0 hm)).2.1
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc h.2
    rw [hsp.1] at hk; exact hk
lemma r1V2_of_rep (idx : Fin 16) :
    annihilate (fun S : Truncation 2 => v2Fun S.val) (r1Rep idx) = (FastM.r1V2ValM idx.val : ℝ) := by
  have h := t_checkR1V2; unfold FastM.checkR1V2 at h; simp only [Bool.and_eq_true] at h
  fin_cases idx
  · rcases hrep : FastM.r1GetM 0 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨0, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 0) [(0, 13, 22, 0, 1, 2, 23, 0), (2, 13, 22, 1, 2, 2, 23, 1), (3, 13, 22, 1, 3, 2, 9, 0), (5, 13, 22, 1, 5, 2, 9, 1), (6, 13, 22, 1, 6, 2, 17, 16), (7, 13, 22, 1, 7, 2, 5, 16), (8, 13, 22, 1, 8, 2, 17, 18), (9, 13, 22, 1, 9, 2, 10, 0), (11, 13, 22, 1, 11, 2, 10, 1), (13, 22, 0, 1, 0, 1, 2, 0), (15, 13, 22, 1, 15, 2, 2, 17), (17, 13, 22, 1, 17, 2, 2, 19), (18, 13, 22, 1, 18, 2, 18, 0), (19, 13, 22, 1, 19, 2, 6, 0), (20, 13, 22, 1, 20, 2, 18, 1), (21, 13, 22, 1, 21, 2, 3, 16), (22, 13, 0, 1, 0, 1, 0, 0), (23, 13, 22, 1, 23, 2, 3, 18), (24, 13, 22, 1, 24, 2, 13, 17), (25, 13, 22, 1, 25, 2, 0, 2), (26, 13, 22, 1, 26, 2, 13, 19)] = true := by
      rw [show p1 = (FastM.r1GetM 0).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 0).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 0).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 1 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨1, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 1) [(0, 13, 22, 0, 9, 2, 24, 0), (1, 13, 22, 1, 9, 2, 10, 0), (2, 13, 22, 2, 9, 2, 19, 0), (3, 13, 22, 3, 9, 2, 10, 16), (5, 13, 22, 5, 9, 2, 2, 0), (6, 13, 22, 6, 9, 2, 19, 16), (7, 13, 22, 7, 9, 2, 2, 16), (8, 13, 22, 8, 9, 2, 14, 0), (11, 13, 22, 9, 11, 2, 7, 0), (13, 22, 0, 9, 0, 1, 3, 0), (15, 13, 22, 9, 15, 2, 7, 16), (17, 13, 22, 9, 17, 2, 1, 1), (18, 13, 22, 9, 18, 2, 25, 0), (19, 13, 22, 9, 19, 2, 11, 0), (20, 13, 22, 9, 20, 2, 20, 1), (21, 13, 22, 9, 21, 2, 11, 16), (22, 13, 0, 9, 0, 1, 0, 32), (23, 13, 22, 9, 23, 2, 4, 18), (24, 13, 22, 9, 24, 2, 20, 17), (25, 13, 22, 9, 25, 2, 4, 2), (26, 13, 22, 9, 26, 2, 15, 3)] = true := by
      rw [show p1 = (FastM.r1GetM 1).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 1).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 1).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 2 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨2, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 2) [(0, 13, 22, 0, 19, 2, 21, 0), (1, 13, 22, 1, 19, 2, 6, 0), (2, 13, 22, 2, 19, 2, 21, 1), (3, 13, 22, 3, 19, 2, 3, 0), (5, 13, 22, 5, 19, 2, 3, 1), (6, 13, 22, 6, 19, 2, 16, 0), (7, 13, 22, 7, 19, 2, 0, 0), (8, 13, 22, 8, 19, 2, 16, 1), (9, 13, 22, 9, 19, 2, 11, 0), (11, 13, 22, 11, 19, 2, 11, 1), (13, 22, 0, 19, 0, 1, 4, 0), (15, 13, 22, 15, 19, 2, 4, 0), (17, 13, 22, 17, 19, 2, 4, 1), (18, 13, 22, 18, 19, 2, 26, 0), (20, 13, 22, 19, 20, 2, 26, 1), (21, 13, 22, 19, 21, 2, 12, 0), (22, 13, 0, 19, 0, 1, 0, 4), (23, 13, 22, 19, 23, 2, 12, 1), (24, 13, 22, 19, 24, 2, 22, 16), (25, 13, 22, 19, 25, 2, 8, 20), (26, 13, 22, 19, 26, 2, 22, 18)] = true := by
      rw [show p1 = (FastM.r1GetM 2).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 2).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 2).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 3 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨3, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 3) [(1, 13, 22, 0, 1, 2, 23, 0), (2, 13, 22, 0, 2, 2, 31, 0), (3, 13, 22, 0, 3, 2, 23, 16), (5, 13, 22, 0, 5, 2, 17, 1), (6, 13, 22, 0, 6, 2, 31, 16), (7, 13, 22, 0, 7, 2, 17, 17), (8, 13, 22, 0, 8, 2, 28, 1), (9, 13, 22, 0, 9, 2, 24, 0), (11, 13, 22, 0, 11, 2, 19, 1), (13, 22, 0, 0, 0, 1, 5, 0), (15, 13, 22, 0, 15, 2, 19, 17), (17, 13, 22, 0, 17, 2, 14, 3), (18, 13, 22, 0, 18, 2, 32, 0), (19, 13, 22, 0, 19, 2, 21, 0), (20, 13, 22, 0, 20, 2, 29, 1), (21, 13, 22, 0, 21, 2, 21, 16), (22, 13, 0, 0, 0, 1, 1, 0), (23, 13, 22, 0, 23, 2, 16, 18), (24, 13, 22, 0, 24, 2, 29, 17), (25, 13, 22, 0, 25, 2, 16, 2), (26, 13, 22, 0, 26, 2, 27, 3)] = true := by
      rw [show p1 = (FastM.r1GetM 3).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 3).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 3).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 4 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨4, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 4) [(0, 13, 22, 0, 18, 2, 32, 0), (1, 13, 22, 1, 18, 2, 18, 0), (2, 13, 22, 2, 18, 2, 29, 0), (3, 13, 22, 3, 18, 2, 18, 16), (5, 13, 22, 5, 18, 2, 13, 0), (6, 13, 22, 6, 18, 2, 29, 16), (7, 13, 22, 7, 18, 2, 13, 16), (8, 13, 22, 8, 18, 2, 27, 0), (9, 13, 22, 9, 18, 2, 25, 0), (11, 13, 22, 11, 18, 2, 20, 0), (13, 22, 0, 18, 0, 1, 6, 0), (15, 13, 22, 15, 18, 2, 20, 16), (17, 13, 22, 17, 18, 2, 15, 0), (19, 13, 22, 18, 19, 2, 26, 0), (20, 13, 22, 18, 20, 2, 33, 0), (21, 13, 22, 18, 21, 2, 26, 16), (22, 13, 0, 18, 0, 1, 1, 4), (23, 13, 22, 18, 23, 2, 22, 1), (24, 13, 22, 18, 24, 2, 33, 16), (25, 13, 22, 18, 25, 2, 22, 17), (26, 13, 22, 18, 26, 2, 30, 5)] = true := by
      rw [show p1 = (FastM.r1GetM 4).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 4).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 4).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 5 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨5, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 5) [(0, 4, 22, 0, 1, 2, 70, 0), (2, 4, 22, 1, 2, 2, 70, 1), (3, 4, 22, 1, 3, 2, 41, 0), (4, 22, 0, 1, 0, 1, 2, 0), (5, 4, 22, 1, 5, 2, 41, 1), (6, 4, 22, 1, 6, 2, 67, 16), (7, 4, 22, 1, 7, 2, 38, 16), (8, 4, 22, 1, 8, 2, 67, 18), (9, 4, 22, 1, 9, 2, 42, 0), (11, 4, 22, 1, 11, 2, 42, 1), (15, 4, 22, 1, 15, 2, 36, 17), (17, 4, 22, 1, 17, 2, 36, 19), (18, 4, 22, 1, 18, 2, 68, 0), (19, 4, 22, 1, 19, 2, 39, 0), (20, 4, 22, 1, 20, 2, 68, 1), (21, 4, 22, 1, 21, 2, 37, 4), (22, 4, 0, 1, 0, 1, 4, 4), (23, 4, 22, 1, 23, 2, 37, 5), (24, 4, 22, 1, 24, 2, 65, 17), (25, 4, 22, 1, 25, 2, 34, 2), (26, 4, 22, 1, 26, 2, 65, 19)] = true := by
      rw [show p1 = (FastM.r1GetM 5).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 5).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 5).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 6 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨6, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 6) [(0, 4, 22, 0, 9, 2, 71, 0), (1, 4, 22, 1, 9, 2, 42, 0), (2, 4, 22, 2, 9, 2, 69, 0), (3, 4, 22, 3, 9, 2, 42, 16), (4, 22, 0, 9, 0, 1, 3, 0), (5, 4, 22, 5, 9, 2, 36, 0), (6, 4, 22, 6, 9, 2, 69, 16), (7, 4, 22, 7, 9, 2, 36, 16), (8, 4, 22, 8, 9, 2, 66, 0), (11, 4, 22, 9, 11, 2, 40, 0), (15, 4, 22, 9, 15, 2, 40, 16), (17, 4, 22, 9, 17, 2, 35, 1), (18, 4, 22, 9, 18, 2, 71, 4), (19, 4, 22, 9, 19, 2, 42, 4), (20, 4, 22, 9, 20, 2, 69, 4), (21, 4, 22, 9, 21, 2, 42, 20), (22, 4, 0, 9, 0, 1, 3, 4), (23, 4, 22, 9, 23, 2, 36, 4), (24, 4, 22, 9, 24, 2, 69, 20), (25, 4, 22, 9, 25, 2, 36, 20), (26, 4, 22, 9, 26, 2, 66, 4)] = true := by
      rw [show p1 = (FastM.r1GetM 6).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 6).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 6).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 7 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨7, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 7) [(0, 16, 22, 0, 1, 2, 91, 0), (2, 16, 22, 1, 2, 2, 91, 1), (3, 16, 22, 1, 3, 2, 58, 0), (5, 16, 22, 1, 5, 2, 58, 1), (6, 16, 22, 1, 6, 2, 79, 0), (7, 16, 22, 1, 7, 2, 53, 0), (8, 16, 22, 1, 8, 2, 79, 1), (9, 16, 22, 1, 9, 2, 58, 8), (11, 16, 22, 1, 11, 2, 58, 9), (15, 16, 22, 1, 15, 2, 47, 0), (16, 22, 0, 1, 0, 1, 2, 0), (17, 16, 22, 1, 17, 2, 47, 1), (18, 16, 22, 1, 18, 2, 79, 8), (19, 16, 22, 1, 19, 2, 53, 8), (20, 16, 22, 1, 20, 2, 79, 9), (21, 16, 22, 1, 21, 2, 47, 8), (22, 16, 0, 1, 0, 1, 2, 8), (23, 16, 22, 1, 23, 2, 47, 9), (24, 16, 22, 1, 24, 2, 72, 17), (25, 16, 22, 1, 25, 2, 43, 2), (26, 16, 22, 1, 26, 2, 72, 19)] = true := by
      rw [show p1 = (FastM.r1GetM 7).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 7).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 7).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 8 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨8, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 8) [(0, 16, 22, 0, 3, 2, 92, 0), (1, 16, 22, 1, 3, 2, 58, 0), (2, 16, 22, 2, 3, 2, 80, 0), (5, 16, 22, 3, 5, 2, 54, 0), (6, 16, 22, 3, 6, 2, 93, 0), (7, 16, 22, 3, 7, 2, 59, 0), (8, 16, 22, 3, 8, 2, 81, 1), (9, 16, 22, 3, 9, 2, 60, 0), (11, 16, 22, 3, 11, 2, 46, 1), (15, 16, 22, 3, 15, 2, 61, 0), (16, 22, 0, 3, 0, 1, 2, 16), (17, 16, 22, 3, 17, 2, 49, 1), (18, 16, 22, 3, 18, 2, 83, 8), (19, 16, 22, 3, 19, 2, 48, 8), (20, 16, 22, 3, 20, 2, 73, 8), (21, 16, 22, 3, 21, 2, 55, 8), (22, 16, 0, 3, 0, 1, 3, 8), (23, 16, 22, 3, 23, 2, 45, 9), (24, 16, 22, 3, 24, 2, 84, 17), (25, 16, 22, 3, 25, 2, 50, 2), (26, 16, 22, 3, 26, 2, 74, 19)] = true := by
      rw [show p1 = (FastM.r1GetM 8).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 8).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 8).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 9 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨9, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 9) [(0, 16, 22, 0, 7, 2, 82, 0), (1, 16, 22, 1, 7, 2, 53, 0), (2, 16, 22, 2, 7, 2, 82, 1), (3, 16, 22, 3, 7, 2, 59, 0), (5, 16, 22, 5, 7, 2, 59, 1), (6, 16, 22, 6, 7, 2, 94, 0), (8, 16, 22, 7, 8, 2, 94, 1), (9, 16, 22, 7, 9, 2, 48, 0), (11, 16, 22, 7, 11, 2, 48, 1), (15, 16, 22, 7, 15, 2, 62, 0), (16, 22, 0, 7, 0, 1, 2, 2), (17, 16, 22, 7, 17, 2, 62, 1), (18, 16, 22, 7, 18, 2, 75, 0), (19, 16, 22, 7, 19, 2, 44, 0), (20, 16, 22, 7, 20, 2, 75, 1), (21, 16, 22, 7, 21, 2, 51, 8), (22, 16, 0, 7, 0, 1, 4, 8), (23, 16, 22, 7, 23, 2, 51, 9), (24, 16, 22, 7, 24, 2, 85, 17), (25, 16, 22, 7, 25, 2, 56, 2), (26, 16, 22, 7, 26, 2, 85, 19)] = true := by
      rw [show p1 = (FastM.r1GetM 9).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 9).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 9).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 10 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨10, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 10) [(0, 16, 22, 0, 15, 2, 86, 0), (1, 16, 22, 1, 15, 2, 47, 0), (2, 16, 22, 2, 15, 2, 76, 0), (3, 16, 22, 3, 15, 2, 61, 0), (5, 16, 22, 5, 15, 2, 49, 0), (6, 16, 22, 6, 15, 2, 95, 0), (7, 16, 22, 7, 15, 2, 62, 0), (8, 16, 22, 8, 15, 2, 87, 0), (9, 16, 22, 9, 15, 2, 55, 0), (11, 16, 22, 11, 15, 2, 45, 0), (16, 22, 0, 15, 0, 1, 3, 2), (17, 16, 22, 15, 17, 2, 57, 2), (18, 16, 22, 15, 18, 2, 88, 0), (19, 16, 22, 15, 19, 2, 51, 0), (20, 16, 22, 15, 20, 2, 77, 1), (21, 16, 22, 15, 21, 2, 63, 16), (22, 16, 0, 15, 0, 1, 4, 32), (23, 16, 22, 15, 23, 2, 52, 19), (24, 16, 22, 15, 24, 2, 96, 17), (25, 16, 22, 15, 25, 2, 64, 2), (26, 16, 22, 15, 26, 2, 89, 3)] = true := by
      rw [show p1 = (FastM.r1GetM 10).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 10).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 10).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 11 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨11, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 11) [(0, 10, 22, 0, 19, 2, 90, 0), (1, 10, 22, 1, 19, 2, 56, 0), (2, 10, 22, 2, 19, 2, 90, 1), (3, 10, 22, 3, 19, 2, 50, 0), (5, 10, 22, 5, 19, 2, 50, 1), (6, 10, 22, 6, 19, 2, 78, 0), (7, 10, 22, 7, 19, 2, 43, 0), (8, 10, 22, 8, 19, 2, 78, 1), (9, 10, 22, 9, 19, 2, 64, 0), (10, 22, 0, 19, 0, 1, 4, 0), (11, 10, 22, 11, 19, 2, 64, 1), (15, 10, 22, 15, 19, 2, 50, 14), (17, 10, 22, 17, 19, 2, 50, 15), (18, 10, 22, 18, 19, 2, 97, 0), (20, 10, 22, 19, 20, 2, 97, 1), (21, 10, 22, 19, 21, 2, 64, 14), (22, 10, 0, 19, 0, 1, 4, 14), (23, 10, 22, 19, 23, 2, 64, 15), (24, 10, 22, 19, 24, 2, 90, 14), (25, 10, 22, 19, 25, 2, 56, 14), (26, 10, 22, 19, 26, 2, 90, 15)] = true := by
      rw [show p1 = (FastM.r1GetM 11).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 11).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 11).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 12 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨12, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 12) [(1, 4, 22, 0, 1, 2, 70, 0), (2, 4, 22, 0, 2, 2, 101, 0), (3, 4, 22, 0, 3, 2, 70, 16), (4, 22, 0, 0, 0, 1, 5, 0), (5, 4, 22, 0, 5, 2, 67, 1), (6, 4, 22, 0, 6, 2, 101, 16), (7, 4, 22, 0, 7, 2, 67, 17), (8, 4, 22, 0, 8, 2, 99, 1), (9, 4, 22, 0, 9, 2, 71, 0), (11, 4, 22, 0, 11, 2, 69, 1), (15, 4, 22, 0, 15, 2, 69, 17), (17, 4, 22, 0, 17, 2, 66, 3), (18, 4, 22, 0, 18, 2, 102, 0), (19, 4, 22, 0, 19, 2, 68, 4), (20, 4, 22, 0, 20, 2, 100, 1), (21, 4, 22, 0, 21, 2, 68, 20), (22, 4, 0, 0, 0, 1, 6, 4), (23, 4, 22, 0, 23, 2, 65, 4), (24, 4, 22, 0, 24, 2, 100, 17), (25, 4, 22, 0, 25, 2, 65, 20), (26, 4, 22, 0, 26, 2, 98, 3)] = true := by
      rw [show p1 = (FastM.r1GetM 12).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 12).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 12).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 13 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨13, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 13) [(1, 16, 22, 0, 1, 2, 91, 0), (2, 16, 22, 0, 2, 2, 109, 0), (3, 16, 22, 0, 3, 2, 92, 0), (5, 16, 22, 0, 5, 2, 80, 1), (6, 16, 22, 0, 6, 2, 110, 0), (7, 16, 22, 0, 7, 2, 82, 0), (8, 16, 22, 0, 8, 2, 105, 1), (9, 16, 22, 0, 9, 2, 92, 8), (11, 16, 22, 0, 11, 2, 80, 9), (15, 16, 22, 0, 15, 2, 86, 0), (16, 22, 0, 0, 0, 1, 5, 0), (17, 16, 22, 0, 17, 2, 76, 1), (18, 16, 22, 0, 18, 2, 110, 8), (19, 16, 22, 0, 19, 2, 82, 8), (20, 16, 22, 0, 20, 2, 105, 9), (21, 16, 22, 0, 21, 2, 86, 8), (22, 16, 0, 0, 0, 1, 5, 8), (23, 16, 22, 0, 23, 2, 76, 9), (24, 16, 22, 0, 24, 2, 106, 17), (25, 16, 22, 0, 25, 2, 78, 2), (26, 16, 22, 0, 26, 2, 103, 19)] = true := by
      rw [show p1 = (FastM.r1GetM 13).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 13).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 13).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 14 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨14, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 14) [(0, 16, 22, 0, 6, 2, 110, 0), (1, 16, 22, 1, 6, 2, 79, 0), (2, 16, 22, 2, 6, 2, 105, 0), (3, 16, 22, 3, 6, 2, 93, 0), (5, 16, 22, 5, 6, 2, 81, 0), (7, 16, 22, 6, 7, 2, 94, 0), (8, 16, 22, 6, 8, 2, 111, 0), (9, 16, 22, 6, 9, 2, 83, 0), (11, 16, 22, 6, 11, 2, 73, 1), (15, 16, 22, 6, 15, 2, 95, 0), (16, 22, 0, 6, 0, 1, 5, 2), (17, 16, 22, 6, 17, 2, 87, 1), (18, 16, 22, 6, 18, 2, 107, 0), (19, 16, 22, 6, 19, 2, 75, 8), (20, 16, 22, 6, 20, 2, 104, 1), (21, 16, 22, 6, 21, 2, 88, 8), (22, 16, 0, 6, 0, 1, 6, 8), (23, 16, 22, 6, 23, 2, 77, 8), (24, 16, 22, 6, 24, 2, 112, 17), (25, 16, 22, 6, 25, 2, 90, 2), (26, 16, 22, 6, 26, 2, 108, 19)] = true := by
      rw [show p1 = (FastM.r1GetM 14).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 14).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 14).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.r1GetM 15 with ⟨p1, p2, q, w⟩
    have hm := r1GetM_mem ⟨15, by omega⟩; simp only [hrep] at hm
    have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
    have hrc : (modeOfList (FastM.mkR1M p1 p2 q)).card = 6 := by
      rw [hsp.1]; exact (Finset.mem_filter.mp (mkR1_mem_R1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)).2.1
    have hchk_k : FastM.chkV2A (FastM.mkR1M p1 p2 q) (FastM.r1V2ValM 15) [(0, 12, 22, 0, 18, 2, 112, 0), (1, 12, 22, 1, 18, 2, 84, 0), (2, 12, 22, 2, 18, 2, 106, 0), (3, 12, 22, 3, 18, 2, 85, 0), (5, 12, 22, 5, 18, 2, 72, 0), (6, 12, 22, 6, 18, 2, 108, 0), (7, 12, 22, 7, 18, 2, 74, 0), (8, 12, 22, 8, 18, 2, 103, 0), (9, 12, 22, 9, 18, 2, 96, 0), (11, 12, 22, 11, 18, 2, 84, 45), (12, 22, 0, 18, 0, 1, 6, 0), (15, 12, 22, 15, 18, 2, 89, 16), (17, 12, 22, 17, 18, 2, 74, 45), (19, 12, 22, 18, 19, 2, 96, 45), (20, 12, 22, 18, 20, 2, 112, 45), (21, 12, 22, 18, 21, 2, 97, 16), (22, 12, 0, 18, 0, 1, 6, 30), (23, 12, 22, 18, 23, 2, 85, 45), (24, 12, 22, 18, 24, 2, 113, 16), (25, 12, 22, 18, 25, 2, 89, 30), (26, 12, 22, 18, 26, 2, 108, 45)] = true := by
      rw [show p1 = (FastM.r1GetM 15).1 from congrArg Prod.fst hrep.symm,
          show p2 = (FastM.r1GetM 15).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q = (FastM.r1GetM 15).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.2
    have hk := chkV2A_sound' hsp.2.1 hsp.2.2 hrc hchk_k
    simpa [r1Rep, hrep, hsp.1] using hk
lemma t2V2_of_rep (idx : Fin 44) :
    createHole 2 (fun S : Truncation 2 => v2Fun S.val) (t2Rep idx) = (FastM.t2V2ValM idx.val : ℝ) := by
  have h := t_checkT2V2; unfold FastM.checkT2V2 at h; simp only [Bool.and_eq_true] at h
  fin_cases idx
  · rcases hrep : FastM.t2GetM 0 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨0, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 0) [(4, 4, 13, 11, 15, 2, 1, 4), (10, 10, 13, 11, 15, 2, 0, 38), (12, 12, 13, 11, 15, 2, 0, 46), (14, 13, 14, 11, 15, 2, 0, 40), (16, 13, 16, 11, 15, 2, 0, 32), (22, 13, 22, 11, 15, 2, 1, 0)] = true := by
      rw [show p = (FastM.t2GetM 0).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 0).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 0).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 1 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨1, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 1) [(4, 4, 13, 5, 9, 2, 4, 22), (10, 10, 13, 5, 9, 2, 4, 36), (12, 12, 13, 5, 9, 2, 3, 44), (14, 13, 14, 5, 9, 2, 3, 24), (16, 13, 16, 5, 9, 2, 2, 9), (22, 13, 22, 5, 9, 2, 2, 0)] = true := by
      rw [show p = (FastM.t2GetM 1).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 1).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 1).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 2 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨2, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 2) [(4, 4, 13, 3, 5, 2, 8, 0), (10, 10, 13, 3, 5, 2, 7, 12), (12, 12, 13, 3, 5, 2, 6, 28), (14, 13, 14, 3, 5, 2, 6, 24), (16, 13, 16, 3, 5, 2, 7, 8), (22, 13, 22, 3, 5, 2, 5, 0)] = true := by
      rw [show p = (FastM.t2GetM 2).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 2).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 2).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 3 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨3, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 3) [(4, 4, 13, 1, 3, 2, 12, 4), (10, 10, 13, 1, 3, 2, 11, 12), (12, 12, 13, 1, 3, 2, 11, 28), (14, 13, 14, 1, 3, 2, 10, 24), (16, 13, 16, 1, 3, 2, 10, 8), (22, 13, 22, 1, 3, 2, 9, 0)] = true := by
      rw [show p = (FastM.t2GetM 3).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 3).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 3).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 4 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨4, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 4) [(4, 4, 13, 8, 9, 2, 15, 7), (10, 10, 13, 8, 9, 2, 16, 36), (12, 12, 13, 8, 9, 2, 16, 44), (14, 13, 14, 8, 9, 2, 13, 25), (16, 13, 16, 8, 9, 2, 13, 9), (22, 13, 22, 8, 9, 2, 14, 0)] = true := by
      rw [show p = (FastM.t2GetM 4).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 4).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 4).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 5 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨5, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 5) [(4, 4, 13, 2, 3, 2, 22, 4), (10, 10, 13, 2, 3, 2, 20, 13), (12, 12, 13, 2, 3, 2, 21, 28), (14, 13, 14, 2, 3, 2, 18, 24), (16, 13, 16, 2, 3, 2, 19, 8), (22, 13, 22, 2, 3, 2, 17, 0)] = true := by
      rw [show p = (FastM.t2GetM 5).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 5).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 5).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 6 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨6, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 6) [(4, 4, 13, 0, 1, 2, 26, 4), (10, 10, 13, 0, 1, 2, 26, 12), (12, 12, 13, 0, 1, 2, 25, 28), (14, 13, 14, 0, 1, 2, 24, 24), (16, 13, 16, 0, 1, 2, 23, 8), (22, 13, 22, 0, 1, 2, 23, 0)] = true := by
      rw [show p = (FastM.t2GetM 6).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 6).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 6).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 7 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨7, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 7) [(4, 4, 13, 8, 18, 2, 27, 7), (10, 10, 13, 8, 18, 2, 27, 14), (12, 12, 13, 8, 18, 2, 27, 30), (14, 13, 14, 8, 18, 2, 27, 25), (16, 13, 16, 8, 18, 2, 27, 9), (22, 13, 22, 8, 18, 2, 27, 0)] = true := by
      rw [show p = (FastM.t2GetM 7).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 7).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 7).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 8 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨8, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 8) [(4, 4, 13, 2, 6, 2, 30, 0), (10, 10, 13, 2, 6, 2, 29, 13), (12, 12, 13, 2, 6, 2, 29, 29), (14, 13, 14, 2, 6, 2, 29, 24), (16, 13, 16, 2, 6, 2, 29, 8), (22, 13, 22, 2, 6, 2, 28, 0)] = true := by
      rw [show p = (FastM.t2GetM 8).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 8).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 8).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 9 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨9, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 9) [(4, 4, 13, 0, 2, 2, 33, 4), (10, 10, 13, 0, 2, 2, 33, 12), (12, 12, 13, 0, 2, 2, 32, 28), (14, 13, 14, 0, 2, 2, 32, 24), (16, 13, 16, 0, 2, 2, 31, 8), (22, 13, 22, 0, 2, 2, 31, 0)] = true := by
      rw [show p = (FastM.t2GetM 9).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 9).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 9).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 10 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨10, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 10) [(4, 4, 22, 7, 19, 2, 34, 0), (10, 10, 22, 7, 19, 2, 43, 0), (12, 12, 22, 7, 19, 2, 45, 28), (13, 13, 22, 7, 19, 2, 0, 0), (14, 14, 22, 7, 19, 2, 45, 24), (16, 16, 22, 7, 19, 2, 44, 0)] = true := by
      rw [show p = (FastM.t2GetM 10).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 10).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 10).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 11 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨11, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 11) [(4, 4, 22, 11, 15, 2, 35, 0), (10, 10, 22, 11, 15, 2, 45, 3), (12, 12, 22, 11, 15, 2, 45, 19), (13, 13, 22, 11, 15, 2, 1, 0), (14, 14, 22, 11, 15, 2, 45, 16), (16, 16, 22, 11, 15, 2, 45, 0)] = true := by
      rw [show p = (FastM.t2GetM 11).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 11).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 11).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 12 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨12, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 12) [(4, 4, 22, 5, 9, 2, 36, 0), (10, 10, 22, 5, 9, 2, 49, 2), (12, 12, 22, 5, 9, 2, 47, 18), (13, 13, 22, 5, 9, 2, 2, 0), (14, 14, 22, 5, 9, 2, 48, 16), (16, 16, 22, 5, 9, 2, 46, 0)] = true := by
      rw [show p = (FastM.t2GetM 12).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 12).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 12).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 13 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨13, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 13) [(4, 4, 22, 3, 19, 2, 37, 0), (10, 10, 22, 3, 19, 2, 50, 0), (12, 12, 22, 3, 19, 2, 51, 28), (13, 13, 22, 3, 19, 2, 3, 0), (14, 14, 22, 3, 19, 2, 47, 24), (16, 16, 22, 3, 19, 2, 48, 8)] = true := by
      rw [show p = (FastM.t2GetM 13).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 13).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 13).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 14 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨14, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 14) [(4, 4, 22, 15, 19, 2, 36, 21), (10, 10, 22, 15, 19, 2, 50, 14), (12, 12, 22, 15, 19, 2, 52, 0), (13, 13, 22, 15, 19, 2, 4, 0), (14, 14, 22, 15, 19, 2, 49, 24), (16, 16, 22, 15, 19, 2, 51, 0)] = true := by
      rw [show p = (FastM.t2GetM 14).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 14).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 14).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 15 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨15, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 15) [(4, 4, 22, 3, 5, 2, 38, 0), (10, 10, 22, 3, 5, 2, 54, 2), (12, 12, 22, 3, 5, 2, 53, 18), (13, 13, 22, 3, 5, 2, 5, 0), (14, 14, 22, 3, 5, 2, 53, 16), (16, 16, 22, 3, 5, 2, 54, 0)] = true := by
      rw [show p = (FastM.t2GetM 15).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 15).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 15).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 16 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨16, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 16) [(4, 4, 22, 1, 19, 2, 39, 0), (10, 10, 22, 1, 19, 2, 56, 0), (12, 12, 22, 1, 19, 2, 55, 28), (13, 13, 22, 1, 19, 2, 6, 0), (14, 14, 22, 1, 19, 2, 55, 24), (16, 16, 22, 1, 19, 2, 53, 8)] = true := by
      rw [show p = (FastM.t2GetM 16).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 16).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 16).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 17 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨17, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 17) [(4, 4, 22, 9, 11, 2, 40, 0), (10, 10, 22, 9, 11, 2, 57, 0), (12, 12, 22, 9, 11, 2, 55, 18), (13, 13, 22, 9, 11, 2, 7, 0), (14, 14, 22, 9, 11, 2, 55, 16), (16, 16, 22, 9, 11, 2, 54, 8)] = true := by
      rw [show p = (FastM.t2GetM 17).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 17).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 17).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 18 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨18, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 18) [(10, 4, 10, 3, 5, 2, 57, 12), (12, 4, 12, 3, 5, 2, 56, 28), (13, 4, 13, 3, 5, 2, 8, 0), (14, 4, 14, 3, 5, 2, 56, 24), (16, 4, 16, 3, 5, 2, 57, 8), (22, 4, 22, 3, 5, 2, 38, 0)] = true := by
      rw [show p = (FastM.t2GetM 18).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 18).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 18).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 19 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨19, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 19) [(4, 4, 22, 1, 3, 2, 41, 0), (10, 10, 22, 1, 3, 2, 59, 2), (12, 12, 22, 1, 3, 2, 59, 18), (13, 13, 22, 1, 3, 2, 9, 0), (14, 14, 22, 1, 3, 2, 58, 16), (16, 16, 22, 1, 3, 2, 58, 0)] = true := by
      rw [show p = (FastM.t2GetM 19).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 19).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 19).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 20 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨20, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 20) [(4, 4, 22, 1, 9, 2, 42, 0), (10, 10, 22, 1, 9, 2, 62, 2), (12, 12, 22, 1, 9, 2, 61, 18), (13, 13, 22, 1, 9, 2, 10, 0), (14, 14, 22, 1, 9, 2, 60, 16), (16, 16, 22, 1, 9, 2, 58, 8)] = true := by
      rw [show p = (FastM.t2GetM 20).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 20).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 20).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 21 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨21, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 21) [(4, 4, 22, 9, 19, 2, 42, 4), (10, 10, 22, 9, 19, 2, 64, 0), (12, 12, 22, 9, 19, 2, 63, 1), (13, 13, 22, 9, 19, 2, 11, 0), (14, 14, 22, 9, 19, 2, 61, 24), (16, 16, 22, 9, 19, 2, 59, 8)] = true := by
      rw [show p = (FastM.t2GetM 21).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 21).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 21).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 22 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨22, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 22) [(4, 4, 22, 19, 21, 2, 41, 4), (10, 10, 22, 19, 21, 2, 64, 14), (12, 12, 22, 19, 21, 2, 64, 30), (13, 13, 22, 19, 21, 2, 12, 0), (14, 14, 22, 19, 21, 2, 62, 24), (16, 16, 22, 19, 21, 2, 62, 8)] = true := by
      rw [show p = (FastM.t2GetM 22).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 22).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 22).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 23 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨23, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 23) [(4, 4, 22, 5, 18, 2, 65, 0), (10, 10, 22, 5, 18, 2, 74, 16), (12, 12, 22, 5, 18, 2, 72, 0), (13, 13, 22, 5, 18, 2, 13, 0), (14, 14, 22, 5, 18, 2, 75, 16), (16, 16, 22, 5, 18, 2, 73, 9)] = true := by
      rw [show p = (FastM.t2GetM 23).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 23).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 23).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 24 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨24, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 24) [(4, 4, 22, 8, 9, 2, 66, 0), (10, 10, 22, 8, 9, 2, 76, 2), (12, 12, 22, 8, 9, 2, 76, 18), (13, 13, 22, 8, 9, 2, 14, 0), (14, 14, 22, 8, 9, 2, 73, 16), (16, 16, 22, 8, 9, 2, 73, 0)] = true := by
      rw [show p = (FastM.t2GetM 24).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 24).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 24).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 25 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨25, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 25) [(4, 4, 22, 17, 18, 2, 66, 7), (10, 10, 22, 17, 18, 2, 74, 37), (12, 12, 22, 17, 18, 2, 74, 45), (13, 13, 22, 17, 18, 2, 15, 0), (14, 14, 22, 17, 18, 2, 77, 16), (16, 16, 22, 17, 18, 2, 77, 0)] = true := by
      rw [show p = (FastM.t2GetM 25).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 25).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 25).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 26 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨26, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 26) [(4, 4, 22, 6, 19, 2, 65, 21), (10, 10, 22, 6, 19, 2, 78, 0), (12, 12, 22, 6, 19, 2, 77, 29), (13, 13, 22, 6, 19, 2, 16, 0), (14, 14, 22, 6, 19, 2, 76, 24), (16, 16, 22, 6, 19, 2, 75, 8)] = true := by
      rw [show p = (FastM.t2GetM 26).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 26).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 26).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 27 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨27, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 27) [(4, 4, 22, 2, 3, 2, 67, 0), (10, 10, 22, 2, 3, 2, 81, 3), (12, 12, 22, 2, 3, 2, 82, 18), (13, 13, 22, 2, 3, 2, 17, 0), (14, 14, 22, 2, 3, 2, 79, 16), (16, 16, 22, 2, 3, 2, 80, 0)] = true := by
      rw [show p = (FastM.t2GetM 27).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 27).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 27).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 28 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨28, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 28) [(4, 4, 22, 1, 18, 2, 68, 0), (10, 10, 22, 1, 18, 2, 85, 16), (12, 12, 22, 1, 18, 2, 84, 0), (13, 13, 22, 1, 18, 2, 18, 0), (14, 14, 22, 1, 18, 2, 83, 24), (16, 16, 22, 1, 18, 2, 79, 8)] = true := by
      rw [show p = (FastM.t2GetM 28).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 28).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 28).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 29 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨29, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 29) [(4, 4, 22, 2, 9, 2, 69, 0), (10, 10, 22, 2, 9, 2, 87, 2), (12, 12, 22, 2, 9, 2, 86, 18), (13, 13, 22, 2, 9, 2, 19, 0), (14, 14, 22, 2, 9, 2, 83, 16), (16, 16, 22, 2, 9, 2, 80, 8)] = true := by
      rw [show p = (FastM.t2GetM 29).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 29).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 29).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 30 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨30, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 30) [(4, 4, 22, 11, 18, 2, 69, 5), (10, 10, 22, 11, 18, 2, 89, 0), (12, 12, 22, 11, 18, 2, 84, 45), (13, 13, 22, 11, 18, 2, 20, 0), (14, 14, 22, 11, 18, 2, 88, 16), (16, 16, 22, 11, 18, 2, 81, 8)] = true := by
      rw [show p = (FastM.t2GetM 30).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 30).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 30).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 31 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨31, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 31) [(4, 4, 22, 0, 19, 2, 68, 4), (10, 10, 22, 0, 19, 2, 90, 0), (12, 12, 22, 0, 19, 2, 88, 28), (13, 13, 22, 0, 19, 2, 21, 0), (14, 14, 22, 0, 19, 2, 86, 24), (16, 16, 22, 0, 19, 2, 82, 8)] = true := by
      rw [show p = (FastM.t2GetM 31).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 31).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 31).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 32 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨32, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 32) [(4, 4, 22, 20, 21, 2, 67, 4), (10, 10, 22, 20, 21, 2, 89, 15), (12, 12, 22, 20, 21, 2, 90, 30), (13, 13, 22, 20, 21, 2, 22, 0), (14, 14, 22, 20, 21, 2, 85, 41), (16, 16, 22, 20, 21, 2, 87, 8)] = true := by
      rw [show p = (FastM.t2GetM 32).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 32).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 32).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 33 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨33, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 33) [(4, 4, 22, 0, 1, 2, 70, 0), (10, 10, 22, 0, 1, 2, 94, 2), (12, 12, 22, 0, 1, 2, 93, 18), (13, 13, 22, 0, 1, 2, 23, 0), (14, 14, 22, 0, 1, 2, 92, 16), (16, 16, 22, 0, 1, 2, 91, 0)] = true := by
      rw [show p = (FastM.t2GetM 33).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 33).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 33).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 34 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨34, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 34) [(4, 4, 22, 0, 9, 2, 71, 0), (10, 10, 22, 0, 9, 2, 95, 2), (12, 12, 22, 0, 9, 2, 95, 18), (13, 13, 22, 0, 9, 2, 24, 0), (14, 14, 22, 0, 9, 2, 92, 24), (16, 16, 22, 0, 9, 2, 92, 8)] = true := by
      rw [show p = (FastM.t2GetM 34).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 34).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 34).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 35 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨35, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 35) [(4, 4, 22, 9, 18, 2, 71, 4), (10, 10, 22, 9, 18, 2, 96, 16), (12, 12, 22, 9, 18, 2, 96, 0), (13, 13, 22, 9, 18, 2, 25, 0), (14, 14, 22, 9, 18, 2, 93, 24), (16, 16, 22, 9, 18, 2, 93, 8)] = true := by
      rw [show p = (FastM.t2GetM 35).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 35).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 35).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 36 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨36, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 36) [(4, 4, 22, 18, 19, 2, 70, 4), (10, 10, 22, 18, 19, 2, 97, 0), (12, 12, 22, 18, 19, 2, 96, 45), (13, 13, 22, 18, 19, 2, 26, 0), (14, 14, 22, 18, 19, 2, 95, 24), (16, 16, 22, 18, 19, 2, 94, 8)] = true := by
      rw [show p = (FastM.t2GetM 36).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 36).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 36).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 37 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨37, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 37) [(4, 4, 22, 8, 18, 2, 98, 0), (10, 10, 22, 8, 18, 2, 103, 16), (12, 12, 22, 8, 18, 2, 103, 0), (13, 13, 22, 8, 18, 2, 27, 0), (14, 14, 22, 8, 18, 2, 104, 16), (16, 16, 22, 8, 18, 2, 104, 0)] = true := by
      rw [show p = (FastM.t2GetM 37).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 37).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 37).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 38 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨38, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 38) [(4, 4, 22, 2, 6, 2, 99, 0), (10, 10, 22, 2, 6, 2, 105, 3), (12, 12, 22, 2, 6, 2, 105, 19), (13, 13, 22, 2, 6, 2, 28, 0), (14, 14, 22, 2, 6, 2, 105, 16), (16, 16, 22, 2, 6, 2, 105, 0)] = true := by
      rw [show p = (FastM.t2GetM 38).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 38).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 38).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 39 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨39, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 39) [(4, 4, 22, 2, 18, 2, 100, 0), (10, 10, 22, 2, 18, 2, 108, 16), (12, 12, 22, 2, 18, 2, 106, 0), (13, 13, 22, 2, 18, 2, 29, 0), (14, 14, 22, 2, 18, 2, 107, 16), (16, 16, 22, 2, 18, 2, 105, 8)] = true := by
      rw [show p = (FastM.t2GetM 39).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 39).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 39).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 40 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨40, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 40) [(10, 4, 10, 2, 6, 2, 108, 38), (12, 4, 12, 2, 6, 2, 108, 46), (13, 4, 13, 2, 6, 2, 30, 0), (14, 4, 14, 2, 6, 2, 108, 40), (16, 4, 16, 2, 6, 2, 108, 32), (22, 4, 22, 2, 6, 2, 99, 0)] = true := by
      rw [show p = (FastM.t2GetM 40).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 40).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 40).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 41 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨41, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 41) [(4, 4, 22, 0, 2, 2, 101, 0), (10, 10, 22, 0, 2, 2, 111, 2), (12, 12, 22, 0, 2, 2, 110, 18), (13, 13, 22, 0, 2, 2, 31, 0), (14, 14, 22, 0, 2, 2, 110, 16), (16, 16, 22, 0, 2, 2, 109, 0)] = true := by
      rw [show p = (FastM.t2GetM 41).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 41).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 41).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 42 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨42, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 42) [(4, 4, 22, 0, 18, 2, 102, 0), (10, 10, 22, 0, 18, 2, 112, 16), (12, 12, 22, 0, 18, 2, 112, 0), (13, 13, 22, 0, 18, 2, 32, 0), (14, 14, 22, 0, 18, 2, 110, 24), (16, 16, 22, 0, 18, 2, 110, 8)] = true := by
      rw [show p = (FastM.t2GetM 42).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 42).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 42).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.1.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
  · rcases hrep : FastM.t2GetM 43 with ⟨p, q1, q2, u⟩
    have hm := t2GetM_mem ⟨43, by omega⟩; simp only [hrep] at hm
    have hsp := mkT2M_spec hm.1 hm.2.2.1 hm.2.2.2 (Nat.ne_of_lt hm.2.1)
    have hchk_k : FastM.chkV2B (FastM.mkT2M p q1 q2) (FastM.t2V2ValM 43) [(4, 4, 22, 18, 20, 2, 101, 4), (10, 10, 22, 18, 20, 2, 113, 0), (12, 12, 22, 18, 20, 2, 112, 45), (13, 13, 22, 18, 20, 2, 33, 0), (14, 14, 22, 18, 20, 2, 112, 41), (16, 16, 22, 18, 20, 2, 111, 8)] = true := by
      rw [show p = (FastM.t2GetM 43).1 from congrArg Prod.fst hrep.symm,
          show q1 = (FastM.t2GetM 43).2.1 from congrArg (fun x => x.2.1) hrep.symm,
          show q2 = (FastM.t2GetM 43).2.2.1 from congrArg (fun x => x.2.2.1) hrep.symm]
      exact h.2
    have hk := chkV2B_sound hsp.2.1 hsp.2.2 (by rw [hsp.1]; exact mkT2_mem_T2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) hchk_k
    simpa [t2Rep, hrep, hsp.1] using hk
lemma s1_bucket_ok (K : ℕ) (hK : K ∈ ([2, 4, 6, 8] : List ℕ).toFinset) :
    FastM.eq5 ((FastM.rangeM 7).foldl (fun a i => let (p, q) := FastM.s1GetM i;
      match Nat.beq (FastM.kineticM (FastM.mkS1M p q)) K with
      | true => FastM.add5 (FastM.s1SzM i) a (FastM.fiveInvRaw (FastM.s1N1M i)) | false => a) (0, 0, 0, 0, 0)) (s1BktZ K) = true := by
  have h := t_checkBucketsS1; unfold FastM.checkBucketsS1 FastM.checkBucketS1 at h; simp only [Bool.and_eq_true] at h
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2
lemma s2_bucket_ok (K : ℕ) (hK : K ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] : List ℕ).toFinset) :
    FastM.eq5 ((FastM.rangeM 114).foldl (fun a i => let (p1, p2, q1, q2) := FastM.s2GetM i;
      match Nat.beq (FastM.kineticM (FastM.mkS2M p1 p2 q1 q2)) K with
      | true => FastM.add5 (FastM.s2SzM i) a (FastM.fiveInvRaw (FastM.s2N2M i)) | false => a) (0, 0, 0, 0, 0)) (s2BktZ K) = true := by
  have h := t_checkBucketsS2; unfold FastM.checkBucketsS2 FastM.checkBucketS2 at h; simp only [Bool.and_eq_true] at h
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

end Sector2Unpack


/-! ### Section 4C (Part 4): `bucket_*_eq`, `r1W_all`, `rho_err_bound`, and `rayleigh_bounds_2` -/

section Sector2Rayleigh

-- 1. Transfer `r1W_of_rep` and `rho_err_rep` to ALL `r ∈ Rsector 1`
lemma r1W_all (hr : r ∈ Rsector 1) :
    ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
      alphaS (insert q r) *
        (∑ p ∈ (insert q r).filter (fun p => ((insert q r).erase p \ fermiSea).card = 1),
          wFun ((insert q r).erase p)) ≤ (992 / 1000 : ℝ) * wFun r := by
  obtain ⟨idx, g, hg⟩ := r1_orbit_spec.2 r hr
  have hrep := r1W_of_rep idx
  rw [← hg] at hrep
  have hlhs :
      ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ r ∧ (insert q r \ fermiSea).card ≤ 2),
        alphaS (insert q r) *
          (∑ p ∈ (insert q r).filter (fun p => ((insert q r).erase p \ fermiSea).card = 1),
            wFun ((insert q r).erase p)) =
      ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ actS g r ∧ (insert q (actS g r) \ fermiSea).card ≤ 2),
        alphaS (insert q (actS g r)) *
          (∑ p ∈ (insert q (actS g r)).filter (fun p => ((insert q (actS g r)).erase p \ fermiSea).card = 1),
            wFun ((insert q (actS g r)).erase p)) := by
    apply Finset.sum_bij (fun q _ => ohAct g q)
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨fun hm => hq.1 (by rcases Finset.mem_image.mp hm with ⟨x, hx, he⟩; exact (ohAct_injective g he) ▸ hx), ?_⟩
      rw [← actS_insert, ← actS_fermiSea g, ← actS_sdiff, actS_card]; exact hq.2
    · intro a _ b _ h; exact ohAct_injective g h
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨ohAct (ohInv g) q, ?_, ohAct_inv_right g q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hm => hq.1 (by rw [← ohAct_inv_right g q]; exact Finset.mem_image_of_mem _ hm), ?_⟩
      have : insert (ohAct (ohInv g) q) r = actS (ohInv g) (insert q (actS g r)) := by rw [actS_insert, actS_inv_left]
      rw [this, ← actS_fermiSea (ohInv g), ← actS_sdiff, actS_card]; exact hq.2
    · intro q _
      rw [← actS_insert, alphaS_inv]
      congr 1; apply Finset.sum_bij (fun p _ => ohAct g p)
      · intro p hp; simp only [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_image_of_mem _ hp.1, ?_⟩
        rw [← actS_erase, ← actS_fermiSea g, ← actS_sdiff, actS_card]; exact hp.2
      · intro a _ b _ h; exact ohAct_injective g h
      · intro p hp; simp only [Finset.mem_filter] at hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp.1
        refine ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
        have := hp.2; rw [← actS_erase, ← actS_fermiSea g, ← actS_sdiff, actS_card] at this; exact this
      · intro p _; rw [← actS_erase, wFun_inv]
  rw [hlhs]; dsimp only at hrep; rwa [wFun_inv] at hrep

lemma rho_err_bound {r : Finset Mode} (hr : r ∈ Rsector 1) (i : Fin 7) :
    |rhoTrueFun r i - rhoTabVal r i| ≤ 16 / 10 ^ 12 := by
  obtain ⟨idx, g, hg⟩ := r1_orbit_spec.2 r hr
  have hrep := rho_err_rep idx (permS0 g i)
  rw [← hg, rhoTrueFun_equiv, rhoTabVal_equiv, ← mul_sub, abs_mul] at hrep
  have hunit : |chi g * permSign g r| = 1 := by
    have hsq : (chi g * permSign g r) ^ 2 = 1 := by rw [mul_pow, chi_sq, permSign_sq, one_mul]
    nlinarith [abs_nonneg (chi g * permSign g r), sq_abs (chi g * permSign g r)]
  rwa [hunit, one_mul] at hrep

-- 2. Clean helper: `fiveInvOf` is `permS0`-invariant (direct proof via `permS0_three` and `permS0_opp`)
lemma permS0_three (g : Fin 48) : permS0 g 3 = 3 := by
  apply s0Mode_inj; rw [s0Mode_permS0]
  have hzero : ∀ ax : Fin 3, momentum (s0Mode 3) ax = 0 := by decide
  have hm := ohAct_momentum g (s0Mode 3)
  have h0 := hm.1; have h1 := hm.2.1; have h2 := hm.2.2
  simp only [hzero, ite_self, neg_zero] at h0 h1 h2
  apply funext; intro ax; fin_cases ax
  · change ((ohAct g (s0Mode 3) 0).val : ℤ) - 1 = 0 at h0; exact Fin.ext (by change (ohAct g (s0Mode 3) 0).val = 1; omega)
  · change ((ohAct g (s0Mode 3) 1).val : ℤ) - 1 = 0 at h1; exact Fin.ext (by change (ohAct g (s0Mode 3) 1).val = 1; omega)
  · change ((ohAct g (s0Mode 3) 2).val : ℤ) - 1 = 0 at h2; exact Fin.ext (by change (ohAct g (s0Mode 3) 2).val = 1; omega)

lemma permS0_opp (g : Fin 48) (i : Fin 7) : (permS0 g i).val + (permS0 g ⟨6 - i.val, by omega⟩).val = 6 := by
  have hopp : ∀ a : Fin 7, ∀ ax : Fin 3, momentum (s0Mode ⟨6 - a.val, by omega⟩) ax = -momentum (s0Mode a) ax := by decide
  have hsum : ∀ a b : Fin 7, (∀ ax : Fin 3, momentum (s0Mode b) ax = -momentum (s0Mode a) ax) → a.val + b.val = 6 := by decide
  apply hsum (permS0 g i) (permS0 g ⟨6 - i.val, by omega⟩)
  intro ax; rw [s0Mode_permS0, s0Mode_permS0]
  have h1 := ohAct_momentum g (s0Mode i)
  have h2 := ohAct_momentum g (s0Mode ⟨6 - i.val, by omega⟩)
  fin_cases ax
  · change momentum (ohAct g (s0Mode ⟨6 - i.val, _⟩)) 0 = -momentum (ohAct g (s0Mode i)) 0
    rw [h1.1, h2.1, hopp]; dsimp only; split_ifs <;> ring
  · change momentum (ohAct g (s0Mode ⟨6 - i.val, _⟩)) 1 = -momentum (ohAct g (s0Mode i)) 1
    rw [h1.2.1, h2.2.1, hopp]; dsimp only; split_ifs <;> ring
  · change momentum (ohAct g (s0Mode ⟨6 - i.val, _⟩)) 2 = -momentum (ohAct g (s0Mode i)) 2
    rw [h1.2.2, h2.2.2, hopp]; dsimp only; split_ifs <;> ring

lemma fiveInvOf_permS0 (g : Fin 48) (v : Fin 7 → ℝ) :
    fiveInvOf (fun i => v (permS0 g i)) = fiveInvOf v := by
  have hsum_all : ∑ i : Fin 7, v (permS0 g i) = ∑ i : Fin 7, v i :=
    Equiv.sum_comp (permS0Equiv g) v
  have hsum_sq : ∑ i : Fin 7, v (permS0 g i) ^ 2 = ∑ i : Fin 7, v i ^ 2 :=
    Equiv.sum_comp (permS0Equiv g) (fun i => v i ^ 2)
  have hsum_op : ∑ i : Fin 7, v (permS0 g i) * v (permS0 g ⟨6 - i.val, by omega⟩) =
      ∑ i : Fin 7, v i * v ⟨6 - i.val, by omega⟩ := by
    have hcomp := Equiv.sum_comp (permS0Equiv g) (fun i => v i * v ⟨6 - i.val, by omega⟩)
    rw [← hcomp]; apply Finset.sum_congr rfl; intro i _
    dsimp [permS0Equiv]
    have h := permS0_opp g i
    congr 2; exact Fin.ext (by change (permS0 g ⟨6 - i.val, _⟩).val = 6 - (permS0 g i).val; omega)
  have h3 := permS0_three g
  have hsum_s : (v (permS0 g 0) + v (permS0 g 1) + v (permS0 g 2) + v (permS0 g 4) + v (permS0 g 5) + v (permS0 g 6)) =
      (v 0 + v 1 + v 2 + v 4 + v 5 + v 6) := by
    simp only [Fin.sum_univ_seven] at hsum_all; rw [h3] at hsum_all; linarith
  have hsq : (v (permS0 g 0) ^ 2 + v (permS0 g 1) ^ 2 + v (permS0 g 2) ^ 2 + v (permS0 g 4) ^ 2 + v (permS0 g 5) ^ 2 + v (permS0 g 6) ^ 2) =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2) := by
    simp only [Fin.sum_univ_seven] at hsum_sq; rw [h3] at hsum_sq; linarith
  have hop : 2 * (v (permS0 g 0) * v (permS0 g 6) + v (permS0 g 1) * v (permS0 g 5) + v (permS0 g 2) * v (permS0 g 4)) =
      2 * (v 0 * v 6 + v 1 * v 5 + v 2 * v 4) := by
    simp only [Fin.sum_univ_seven] at hsum_op
    norm_num at hsum_op; rw [h3] at hsum_op; linarith
  unfold fiveInvOf; simp only [Prod.mk.injEq, h3, hsum_s, hsq, hop, and_self]

-- 3. Bucket sum equalities connecting `fiveInvQuad` orbit sums to exact integer buckets
lemma bucket_s1_eq_clean (φ : Fin 7 → ℝ) :
    c0 * ∑ s ∈ S1set, alphaS s * fiveInvQuad (fiveInvOf (s1N1Fun s)) φ =
    ∑ K ∈ ([2, 4, 6, 8] : List ℕ).toFinset,
      c0 ^ 2 * (100 / (100 * (K : ℝ) + 179)) / 10 ^ 8 * fiveInvQuad (s1BktR K) φ := by
  have hpart : ∀ K ∈ ([2, 4, 6, 8] : List ℕ).toFinset,
      ∑ s ∈ S1set, (if kineticEnergy s = (K : ℤ) then fiveInvQuad (fiveInvOf (s1N1Fun s)) φ else 0) =
      fiveInvQuad (s1BktR K) φ / 10 ^ 8 := by
    intro K hK
    have hinv : ∀ g s, s ∈ S1set →
        (if kineticEnergy (actS g s) = (K : ℤ) then fiveInvQuad (fiveInvOf (s1N1Fun (actS g s))) φ else 0) =
        (if kineticEnergy s = (K : ℤ) then fiveInvQuad (fiveInvOf (s1N1Fun s)) φ else 0) := by
      intro g s _; rw [ohAct_kinetic]
      split_ifs
      · congr 1
        have heq : s1N1Fun (actS g s) = fun i => chi g * permSign g s * s1N1Fun s (permS0 (ohInv g) i) := by
          funext i; have := s1N1Fun_equiv g s (permS0 (ohInv g) i)
          have hp : permS0 g (permS0 (ohInv g) i) = i := by
            rw [← permS0_mul, ohMul_inv_right]; exact s0Mode_inj (by rw [s0Mode_permS0, ohAct_one])
          rwa [hp] at this
        rw [heq, fiveInvOf_smul_sign (by rw [mul_pow, chi_sq, permSign_sq, one_mul]), fiveInvOf_permS0]
      · rfl
    rw [s1_orbit_spec.1 _ hinv]
    have hchk := s1_bucket_ok K hK
    have heq := eq5_eq_true hchk
    rw [show s1BktR K = fvToR (s1BktZ K) from rfl, ← heq,
        foldl_add5_cond_quad, show fvToR (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) by simp [fvToR],
        fiveInvQuad_zero, zero_add, rangeM_eq_finRange_map, List.map_map,
        list_sum_finRange_eq, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rcases h : FastM.s1GetM i.val with ⟨p, q⟩
    have hke : kineticEnergy (s1Rep i) = (FastM.kineticM (FastM.mkS1M p q) : ℤ) := by
      have := s1Rep_kinetic i; simp only [h] at this; exact this
    simp only [Function.comp, h, Nat.beq_eq, hke, Nat.cast_inj]
    split_ifs
    · rw [fvToR_fiveInvRaw]
      have hf : s1N1Fun (s1Rep i) = fun j => (FastM.s1N1M i.val j.val : ℝ) / 10 ^ 4 :=
        funext fun j => s1N1Fun_of_rep i j
      rw [hf, fiveInvOf_scale]; ring
    · simp
  have hsplit : ∑ s ∈ S1set, alphaS s * fiveInvQuad (fiveInvOf (s1N1Fun s)) φ =
      ∑ K ∈ ([2, 4, 6, 8] : List ℕ).toFinset,
        (c0 / ((K : ℝ) + 179 / 100)) *
          ∑ s ∈ S1set, (if kineticEnergy s = (K : ℤ) then fiveInvQuad (fiveInvOf (s1N1Fun s)) φ else 0) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s hs
    have hkm := s1_kinetic_mem hs
    have hex1 : (s \ fermiSea).card = 1 := (Finset.mem_filter.mp hs).2.2
    have hmem : ∃ K ∈ ([2, 4, 6, 8] : List ℕ).toFinset, kineticEnergy s = (K : ℤ) := by
      rcases hkm with h | h | h | h
      · exact ⟨2, by decide, h⟩
      · exact ⟨4, by decide, h⟩
      · exact ⟨6, by decide, h⟩
      · exact ⟨8, by decide, h⟩
    obtain ⟨K0, hK0, hK0eq⟩ := hmem
    rw [Finset.sum_eq_single K0]
    · simp only [hK0eq, ite_true, alphaS, hex1, Int.cast_natCast]
    · intro K _ hne; rw [ite_eq_right (fun he => hne (by omega)), mul_zero]
    · intro h; exact absurd hK0 h
  rw [hsplit, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro K hK
  rw [hpart K hK]
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl | rfl <;> norm_num
  field_simp [show (K : ℝ) + 179 / 100 ≠ 0 by linarith, show 100 * (K : ℝ) + 179 ≠ 0 by linarith]

lemma bucket_s2_eq (φ : Fin 7 → ℝ) :
    c0 * ∑ s ∈ S2set, alphaS s * fiveInvQuad (fiveInvOf (s2N2Fun s)) φ =
    ∑ K ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] : List ℕ).toFinset,
      c0 ^ 2 * (1100 / (1100 * (K : ℝ) + 919)) / 10 ^ 14 * fiveInvQuad (s2BktR K) φ := by
  have hpart : ∀ K ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] : List ℕ).toFinset,
      ∑ s ∈ S2set, (if kineticEnergy s = (K : ℤ) then fiveInvQuad (fiveInvOf (s2N2Fun s)) φ else 0) =
      fiveInvQuad (s2BktR K) φ / 10 ^ 14 := by
    intro K hK
    have hinv : ∀ g s, s ∈ S2set →
        (if kineticEnergy (actS g s) = (K : ℤ) then fiveInvQuad (fiveInvOf (s2N2Fun (actS g s))) φ else 0) =
        (if kineticEnergy s = (K : ℤ) then fiveInvQuad (fiveInvOf (s2N2Fun s)) φ else 0) := by
      intro g s _; rw [ohAct_kinetic]; split_ifs
      · congr 1
        have heq : s2N2Fun (actS g s) = fun i => chi g * permSign g s * s2N2Fun s (permS0 (ohInv g) i) := by
          funext i; have := s2N2Fun_equiv g s (permS0 (ohInv g) i)
          have hp : permS0 g (permS0 (ohInv g) i) = i := by
            rw [← permS0_mul, ohMul_inv_right]; exact s0Mode_inj (by rw [s0Mode_permS0, ohAct_one])
          rwa [hp] at this
        rw [heq, fiveInvOf_smul_sign (by rw [mul_pow, chi_sq, permSign_sq, one_mul]), fiveInvOf_permS0]
      · rfl
    rw [s2_orbit_spec.1 _ hinv]
    have heq := eq5_eq_true (s2_bucket_ok K hK)
    rw [show s2BktR K = fvToR (s2BktZ K) from rfl, ← heq,
        foldl_add5_cond_quad, show fvToR (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) by simp [fvToR],
        fiveInvQuad_zero, zero_add, rangeM_eq_finRange_map, List.map_map,
        list_sum_finRange_eq, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rcases h : FastM.s2GetM i.val with ⟨p1, p2, q1, q2⟩
    have hke : kineticEnergy (s2Rep i) = (FastM.kineticM (FastM.mkS2M p1 p2 q1 q2) : ℤ) := by
      have := s2Rep_kinetic i; simp only [h] at this; exact this
    simp only [Function.comp, h, Nat.beq_eq, hke, Nat.cast_inj]
    split_ifs
    · rw [fvToR_fiveInvRaw]
      have hf : s2N2Fun (s2Rep i) = fun j => (FastM.s2N2M i.val j.val : ℝ) / 10 ^ 7 :=
        funext fun j => s2N2Fun_of_rep i j
      rw [hf, fiveInvOf_scale]; ring
    · simp
  have hsplit : ∑ s ∈ S2set, alphaS s * fiveInvQuad (fiveInvOf (s2N2Fun s)) φ =
      ∑ K ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] : List ℕ).toFinset,
        (c0 / ((K : ℝ) + 919 / 1100)) *
          ∑ s ∈ S2set, (if kineticEnergy s = (K : ℤ) then fiveInvQuad (fiveInvOf (s2N2Fun s)) φ else 0) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s hs
    have hkm := s2_kinetic_mem hs
    have hex2 : (s \ fermiSea).card = 2 := (Finset.mem_filter.mp hs).2.2
    have hmem : ∃ K ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] : List ℕ).toFinset, kineticEnergy s = (K : ℤ) := by
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hkm ⊢
      rcases hkm with h | h | h | h | h | h | h | h | h | h | h
      · exact ⟨2, by omega, h⟩
      · exact ⟨4, by omega, h⟩
      · exact ⟨6, by omega, h⟩
      · exact ⟨8, by omega, h⟩
      · exact ⟨10, by omega, h⟩
      · exact ⟨12, by omega, h⟩
      · exact ⟨14, by omega, h⟩
      · exact ⟨16, by omega, h⟩
      · exact ⟨18, by omega, h⟩
      · exact ⟨20, by omega, h⟩
      · exact ⟨22, by omega, h⟩
    obtain ⟨K0, hK0, hK0eq⟩ := hmem
    rw [Finset.sum_eq_single K0]
    · simp only [hK0eq, ite_true, alphaS, hex2, show (2 : ℕ) ≠ 1 by omega, ite_false, Int.cast_natCast]
    · intro K _ hne; rw [ite_eq_right (fun he => hne (by omega)), mul_zero]
    · intro h; exact absurd hK0 h
  rw [hsplit, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro K hK
  rw [hpart K hK]
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  field_simp [show (K : ℝ) + 919 / 1100 ≠ 0 by linarith, show 1100 * (K : ℝ) + 919 ≠ 0 by linarith]

lemma bucket_p_eq (φ : Fin 7 → ℝ) :
    ∑ r ∈ Rsector 1, fiveInvQuad (fiveInvOf (fun i => sgnS0R i * pVal (r0Of i, r))) φ =
    fiveInvQuad pBktR φ / 10 ^ 8 := by
  have hinv : ∀ g r, r ∈ Rsector 1 →
      fiveInvQuad (fiveInvOf (fun i => sgnS0R i * pVal (r0Of i, actS g r))) φ =
      fiveInvQuad (fiveInvOf (fun i => sgnS0R i * pVal (r0Of i, r))) φ := by
    intro g r _; congr 1
    have heq : (fun i => sgnS0R i * pVal (r0Of i, actS g r)) =
        fun i => chi g * permSign g r * (sgnS0R (permS0 (ohInv g) i) * pVal (r0Of (permS0 (ohInv g) i), r)) := by
      funext i
      have h1 := sgnS0R_equiv g (permS0 (ohInv g) i)
      have h2 := pVal_equiv g (r0Of (permS0 (ohInv g) i)) r
      have hp : permS0 g (permS0 (ohInv g) i) = i := by
        rw [← permS0_mul, ohMul_inv_right]; exact s0Mode_inj (by rw [s0Mode_permS0, ohAct_one])
      rw [hp] at h1; rw [r0Of_actS, hp] at h2
      rw [h1, h2]
      set r0' := r0Of (permS0 (ohInv g) i)
      have hpr0 := permSign_sq g r0'
      calc (chi g * permSign g r0' * sgnS0R (permS0 (ohInv g) i)) * (permSign g r0' * permSign g r * pVal (r0', r))
          = (permSign g r0' ^ 2) * (chi g * permSign g r * (sgnS0R (permS0 (ohInv g) i) * pVal (r0', r))) := by ring
        _ = chi g * permSign g r * (sgnS0R (permS0 (ohInv g) i) * pVal (r0', r)) := by rw [hpr0, one_mul]
    rw [heq, fiveInvOf_smul_sign (by rw [mul_pow, chi_sq, permSign_sq, one_mul]),
        fiveInvOf_permS0 (ohInv g) (fun i => sgnS0R i * pVal (r0Of i, r))]
  rw [r1_orbit_spec.1 _ hinv]
  have hc := t_checkBucketPAll; unfold FastM.checkBucketPAll FastM.checkBucketP at hc
  simp only [Bool.and_eq_true] at hc
  have heq : (FastM.rangeM 16).foldl (fun a i =>
      let (p1, p2, q0, _) := FastM.r1GetM i
      FastM.add5 (FastM.r1SzM i) a (FastM.fiveInvRaw fun j =>
        let (ip, gp) := (pWitsAllData.getD i []).getD j (0, 0)
        FastM.sgnS0 j * FastM.evalPM (FastM.mkR0M (FastM.s0At j)) (FastM.mkR1M p1 p2 q0) j p1 p2 q0 ip gp)) (0, 0, 0, 0, 0) = pBktZ :=
    eq5_eq_true hc.2
  rw [show pBktR = fvToR pBktZ from rfl, ← heq,
      foldl_add5_quad, show fvToR (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) by simp [fvToR],
      fiveInvQuad_zero, zero_add, rangeM_eq_finRange_map, List.map_map,
      list_sum_finRange_eq, Finset.sum_div]
  apply Finset.sum_congr rfl; intro idx _
  rcases hrep : FastM.r1GetM idx.val with ⟨p1, p2, q0, wtab⟩
  have hm := r1GetM_mem idx; simp only [hrep] at hm
  have hsp := mkR1M_spec hm.2.1 hm.2.2.1 (Nat.ne_of_lt hm.1) hm.2.2.2.1
  have hok_idx := all_rangeM hc.1 idx.isLt
  simp only [Function.comp, hrep] at hok_idx ⊢
  rw [fvToR_fiveInvRaw]
  have hf : (fun i : Fin 7 => sgnS0R i * pVal (r0Of i, r1Rep idx)) =
      fun i : Fin 7 => ((let (ip, gp) := (pWitsAllData.getD idx.val []).getD i.val (0, 0);
        FastM.sgnS0 i.val * FastM.evalPM (FastM.mkR0M (FastM.s0At i.val)) (FastM.mkR1M p1 p2 q0) i.val p1 p2 q0 ip gp : ℤ) : ℝ) / 10 ^ 4 := by
    funext i
    have hi := all_rangeM hok_idx i.isLt
    rcases hpw : (pWitsAllData.getD idx.val []).getD i.val (0, 0) with ⟨ip, gp⟩
    rcases hpm : FastM.pGetM ip with ⟨a, b, c, d, v⟩
    rcases hau : FastM.actHPr1 gp p1 p2 q0 with ⟨u1, u2, w⟩
    simp only [hpw, hpm, hau, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hi
    have hsi : FastM.s0At i.val ∈ s0Nats := by rw [s0At_eq_s0Nats i]; fin_cases i <;> decide
    have hr0sp := mkR0M_spec hsi
    have hpeq := evalPM_eq_pFun hr0sp.1 hr0sp.2.1 hr0sp.2.2 hsp.1 hsp.2.1 hsp.2.2
      hm.2.1 hm.2.2.1 hm.2.2.2.1 hi.1.1.1.1.1 hi.1.1.1.1.2
      (by simp only [hpm, hau]; exact ⟨hi.1.1.1.2, hi.1.1.2, hi.1.2, hi.2⟩)
    simp only [r1Rep, hrep, ← hsp.1, r0Of_eq_mkR0, ← hr0sp.1, pVal, sgnS0R_eq]
    have h1 := congrArg Prod.fst hpw; have h2 := congrArg Prod.snd hpw
    dsimp only [pWitsAllData] at h1 h2
    rw [← hpeq]; push_cast; simp only [h1, h2]; ring
  rw [hf, fiveInvOf_scale]; ring

lemma bucket_u_eq (φ : Fin 7 → ℝ) :
    ∑ t ∈ Tsector 2, fiveInvQuad (fiveInvOf (fun i => u0Val t * (sgnS0R i * e0R i))) φ =
    fiveInvQuad uBktR φ / 10 ^ 14 := by
  have hinv : ∀ g t, t ∈ Tsector 2 →
      fiveInvQuad (fiveInvOf (fun i => u0Val (actS g t) * (sgnS0R i * e0R i))) φ =
      fiveInvQuad (fiveInvOf (fun i => u0Val t * (sgnS0R i * e0R i))) φ := by
    intro g t _; congr 1
    have heq : (fun i => u0Val (actS g t) * (sgnS0R i * e0R i)) =
        fun i => chi g * permSign g t * (u0Val t * (sgnS0R (permS0 (ohInv g) i) * e0R (permS0 (ohInv g) i))) := by
      funext i
      have h1 := sgnS0R_mul_e0R_inv g (permS0 (ohInv g) i)
      have hp : permS0 g (permS0 (ohInv g) i) = i := by
        rw [← permS0_mul, ohMul_inv_right]; exact s0Mode_inj (by rw [s0Mode_permS0, ohAct_one])
      rw [hp] at h1; rw [u0Val_equiv, h1]; ring
    rw [heq, fiveInvOf_smul_sign (by rw [mul_pow, chi_sq, permSign_sq, one_mul]),
        fiveInvOf_permS0 (ohInv g) (fun i => u0Val t * (sgnS0R i * e0R i))]
  rw [t2_orbit_spec.1 _ hinv]
  have hc := t_checkBucketUAll; unfold FastM.checkBucketUAll FastM.checkBucketU at hc
  have heq : (FastM.rangeM 44).foldl (fun a i =>
      let (_, _, _, u) := FastM.t2GetM i
      FastM.add5 (FastM.t2SzM i) a (FastM.fiveInvRaw fun j => u * (FastM.sgnS0 j * FastM.e0At j))) (0, 0, 0, 0, 0) = uBktZ :=
    eq5_eq_true hc
  rw [show uBktR = fvToR uBktZ from rfl, ← heq,
      foldl_add5_quad, show fvToR (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) by simp [fvToR],
      fiveInvQuad_zero, zero_add, rangeM_eq_finRange_map, List.map_map,
      list_sum_finRange_eq, Finset.sum_div]
  apply Finset.sum_congr rfl; intro idx _
  rcases hrep : FastM.t2GetM idx.val with ⟨p, q1, q2, u⟩
  simp only [Function.comp, hrep, fvToR_fiveInvRaw]
  have hu : u0Val (t2Rep idx) = (u : ℝ) / 10 ^ 4 := by
    unfold u0Val; have := u0Fun_of_t2 (idx := idx) (g0 := 0) (actS_one _)
    simp only [hrep, chi_one, permSign_one, one_mul] at this; rw [this]
  have hf : (fun i : Fin 7 => u0Val (t2Rep idx) * (sgnS0R i * e0R i)) =
      fun i : Fin 7 => ((u * (FastM.sgnS0 i.val * FastM.e0At i.val) : ℤ) : ℝ) / 10 ^ 7 := by
    funext i; rw [hu, sgnS0R_eq]; unfold e0R; push_cast; ring
  rw [hf, fiveInvOf_scale]; ring

lemma bucket_rho_eq (φ : Fin 7 → ℝ) :
    ∑ r ∈ Rsector 1, fiveInvQuad (fiveInvOf (rhoTabVal r)) φ =
    fiveInvQuad rhoBktR φ / 10 ^ 24 := by
  have hinv : ∀ g r, r ∈ Rsector 1 →
      fiveInvQuad (fiveInvOf (rhoTabVal (actS g r))) φ =
      fiveInvQuad (fiveInvOf (rhoTabVal r)) φ := by
    intro g r _; congr 1
    have heq : rhoTabVal (actS g r) = fun i => chi g * permSign g r * rhoTabVal r (permS0 (ohInv g) i) := by
      funext i; have := rhoTabVal_equiv g r (permS0 (ohInv g) i)
      have hp : permS0 g (permS0 (ohInv g) i) = i := by
        rw [← permS0_mul, ohMul_inv_right]; exact s0Mode_inj (by rw [s0Mode_permS0, ohAct_one])
      rwa [hp] at this
    rw [heq, fiveInvOf_smul_sign (by rw [mul_pow, chi_sq, permSign_sq, one_mul]), fiveInvOf_permS0]
  rw [r1_orbit_spec.1 _ hinv]
  have hc := t_checkBucketRhoAll; unfold FastM.checkBucketRhoAll FastM.checkBucketRho at hc
  have heq : (FastM.rangeM 16).foldl (fun a i =>
      FastM.add5 (FastM.r1SzM i) a (FastM.fiveInvRaw fun j => FastM.rhoGetM i j)) (0, 0, 0, 0, 0) = rhoBktZ :=
    eq5_eq_true hc
  rw [show rhoBktR = fvToR rhoBktZ from rfl, ← heq,
      foldl_add5_quad, show fvToR (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) by simp [fvToR],
      fiveInvQuad_zero, zero_add, rangeM_eq_finRange_map, List.map_map,
      list_sum_finRange_eq, Finset.sum_div]
  apply Finset.sum_congr rfl; intro idx _
  simp only [Function.comp, fvToR_fiveInvRaw]
  have hf : rhoTabVal (r1Rep idx) = fun i : Fin 7 => (FastM.rhoGetM idx.val i.val : ℝ) / 10 ^ 12 := by
    funext i; unfold rhoTabVal; rw [rhoTabFun_of_r1]
  rw [hf, fiveInvOf_scale]; ring

-- 3. Complete `theorem rayleigh_bounds_2`!
set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem rayleigh_bounds_2 : RayleighBounds 2 (-1790 / 1000) (-1788 / 1000) := by
  constructor
  · -- Lower bound: `∀ ψ, IsNormalized ψ → -1790 / 1000 ≤ rayleighForm ψ`
    intro ψ hnorm
    set lam : ℝ := -1790 / 1000
    set eps : ℝ := 8 / 1000
    set δ : ℝ := 16 / 10 ^ 12
    set φ : Fin 7 → ℝ := fun i => sgnS0R i * annihilate ψ (r0Of i)
    set phat : Finset Mode → ℝ := fun r => ∑ i : Fin 7, sgnS0R i * pVal (r0Of i, r) * φ i
    set η : Finset Mode → ℝ := fun r => annihilate ψ r - phat r
    set uhat : Finset Mode → ℝ := fun t => u0Val t * ∑ i : Fin 7, (sgnS0R i * e0R i) * φ i
    set B : Finset Mode → ℝ := fun s => ∑ p ∈ s.filter (fun p => (s.erase p \ fermiSea).card = 1), removeSign s p * η (s.erase p)
    set A : Finset Mode → ℝ := fun s => ∑ i : Fin 7, (if (s \ fermiSea).card = 1 then s1N1Fun s i else s2N2Fun s i) * φ i
    set ρ : Finset Mode → ℝ := fun r => ∑ i : Fin 7, rhoTrueFun r i * φ i
    set ρtab : Finset Mode → ℝ := fun r => ∑ i : Fin 7, rhoTabVal r i * φ i
    set ψ0 : ℝ := ψ (mkS0T 2)
    have hψ_sq : ∑ S : Truncation 2, ψ S ^ 2 =
        ψ0 ^ 2 + (∑ S ∈ sector 2 1, ψ S ^ 2) + (∑ S ∈ sector 2 2, ψ S ^ 2) := sum_trunc2_eq (fun S => ψ S ^ 2)
    have hRsplit : ∑ R : Finset Mode, annihilate ψ R ^ 2 =
        (∑ R ∈ Rsector 0, annihilate ψ R ^ 2) + (∑ R ∈ Rsector 1, annihilate ψ R ^ 2) +
        (∑ R ∈ Rsector 2, annihilate ψ R ^ 2) := by
      have hsub : ∀ R : Finset Mode, R ∉ Rsector 0 ∪ Rsector 1 ∪ Rsector 2 → annihilate ψ R = 0 := by
        intro R hR; unfold annihilate
        apply Finset.sum_eq_zero; intro S _
        apply Finset.sum_eq_zero; intro m hm
        split_ifs with he
        · exfalso; apply hR
          have hRc : R.card = 6 := by rw [← he, Finset.card_erase_of_mem hm, S.property.1, fermiSea_card]
          have hRle : (R \ fermiSea).card ≤ 2 :=
            (Finset.card_le_card (by rw [← he]; exact Finset.sdiff_subset_sdiff (Finset.erase_subset m S.val) le_rfl)).trans S.property.2
          simp only [Finset.mem_union, Rsector, Finset.mem_filter, Finset.mem_univ, true_and, hRc]; omega
        · rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Rsector 0 ∪ Rsector 1 ∪ Rsector 2))]
      · rw [Finset.sum_union, Finset.sum_union]
        · rw [Finset.disjoint_left]; intro R h0 h1
          simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
        · rw [Finset.disjoint_left]; intro R h01 h2
          simp only [Finset.mem_union, Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2; omega
      · intro R _ hR; simp [hsub R hR]
    have hcar := car_hole_sector 2 ψ
    have hR0_φ : ∑ R ∈ Rsector 0, annihilate ψ R ^ 2 = ∑ i : Fin 7, φ i ^ 2 := by
      rw [sum_Rsector0_eq]; apply Finset.sum_congr rfl; intro i _
      simp only [φ, mul_pow, sgnS0R_sq, one_mul, r0Of]
    have hR1_exp : ∑ R ∈ Rsector 1, annihilate ψ R ^ 2 =
        (∑ R ∈ Rsector 1, phat R ^ 2) + 2 * (∑ R ∈ Rsector 1, η R * phat R) + (∑ R ∈ Rsector 1, η R ^ 2) := by
      have : ∀ R, annihilate ψ R ^ 2 = phat R ^ 2 + 2 * (η R * phat R) + η R ^ 2 := fun R => by simp only [η]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hT2_sq : c0 * ∑ T ∈ Tsector 2, createHole 2 ψ T ^ 2 ≥
        2 * c0 * (∑ T ∈ Tsector 2, uhat T * createHole 2 ψ T) - c0 * ∑ T ∈ Tsector 2, uhat T ^ 2 := by
      have hnn : 0 ≤ c0 * ∑ T ∈ Tsector 2, (createHole 2 ψ T - uhat T) ^ 2 :=
        mul_nonneg (by norm_num [c0]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have : ∑ T ∈ Tsector 2, (createHole 2 ψ T - uhat T) ^ 2 =
          (∑ T ∈ Tsector 2, createHole 2 ψ T ^ 2) - 2 * (∑ T ∈ Tsector 2, uhat T * createHole 2 ψ T) +
          (∑ T ∈ Tsector 2, uhat T ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [Finset.mul_sum]
        refine congrArg (fun x => (∑ T ∈ Tsector 2, createHole 2 ψ T ^ 2) - x + (∑ T ∈ Tsector 2, uhat T ^ 2)) ?_
        apply Finset.sum_congr rfl; intro _ _; ring
      rw [this] at hnn; linarith
    -- Lift `ψ` to a function on `Finset Mode`
    let ψS : Finset Mode → ℝ := fun S =>
      if h : S.card = fermiSea.card ∧ (S \ fermiSea).card ≤ 2 then ψ ⟨S, h⟩ else 0
    have hψS_eq : ∀ S : Truncation 2, ψS S.val = ψ S := fun S => by dsimp only [ψS]; exact dif_pos S.property
    -- Exact linear pairing identity:
    -- `ψ0 * ∑ φ + ∑_{S ∈ S1 ∪ S2} ψS S * (A S + B S) = ∑_{R ∈ R0} ann * ann + ∑_{R ∈ R1} ann * (phat + η) - ∑_{T ∈ T2} uhat * createHole`
    have hS1_mem : ∀ S ∈ S1set, S.card = fermiSea.card ∧ (S \ fermiSea).card ≤ 2 := fun S hS => by
      simp only [S1set, Finset.mem_filter, Finset.mem_univ, true_and] at hS; exact ⟨hS.1.trans fermiSea_card.symm, by omega⟩
    have hS2_mem : ∀ S ∈ S2set, S.card = fermiSea.card ∧ (S \ fermiSea).card ≤ 2 := fun S hS => by
      simp only [S2set, Finset.mem_filter, Finset.mem_univ, true_and] at hS; exact ⟨hS.1.trans fermiSea_card.symm, by omega⟩
    have hdisj12 : Disjoint S1set S2set := by
      rw [Finset.disjoint_left]; intro S h1 h2
      simp only [S1set, S2set, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hpair_id :
        ψ0 * (∑ i : Fin 7, φ i) + ∑ S ∈ S1set ∪ S2set, ψS S * (A S + B S) =
        (∑ i : Fin 7, φ i ^ 2) + (∑ R ∈ Rsector 1, annihilate ψ R ^ 2) -
        (∑ T ∈ Tsector 2, uhat T * createHole 2 ψ T) := by
      -- Expand `annihilate ψ (r0Of i)` and `annihilate ψ R` and `createHole 2 ψ T` via `sum_trunc2_eq`!
      have hann_eq : ∀ R : Finset Mode, R ∈ Rsector 0 ∪ Rsector 1 →
          annihilate ψ R =
          (if R ∈ Rsector 0 then ∑ i : Fin 7, (if r0Of i = R then sgnS0R i * ψ0 else 0) else 0) +
          ∑ S ∈ S1set ∪ S2set, ψS S * ∑ p ∈ S, if S.erase p = R then removeSign S p else 0 := by
        intro R hR; unfold annihilate; rw [sum_trunc2_eq]
        have h0 : (∑ m ∈ (mkS0T 2).val, if (mkS0T 2).val.erase m = R then removeSign (mkS0T 2).val m * ψ0 else 0) =
            if R ∈ Rsector 0 then ∑ i : Fin 7, (if r0Of i = R then sgnS0R i * ψ0 else 0) else 0 := by
          change (∑ m ∈ fermiSea, if fermiSea.erase m = R then removeSign fermiSea m * ψ0 else 0) = _
          by_cases hR0 : R ∈ Rsector 0
          · rw [ite_eq_left hR0, ← Finset.sum_coe_sort fermiSea]
            symm; apply Finset.sum_bij (fun i _ => (⟨s0Mode i, s0Mode_mem i⟩ : fermiSea))
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact s0Mode_inj (congrArg Subtype.val h)
            · intro ⟨m, hm⟩ _; obtain ⟨i, hi⟩ := exists_s0Mode hm; exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩
            · intro i _; rfl
          · rw [ite_eq_right hR0]; apply Finset.sum_eq_zero; intro m hm; apply ite_eq_right; intro he
            apply hR0; rw [← he]; simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rw [Finset.card_erase_of_mem hm, fermiSea_card],
                   by rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _), Finset.card_empty]⟩
        have h12 : (∑ S ∈ sector 2 1, ∑ m ∈ S.val, if S.val.erase m = R then removeSign S.val m * ψ S else 0) +
            (∑ S ∈ sector 2 2, ∑ m ∈ S.val, if S.val.erase m = R then removeSign S.val m * ψ S else 0) =
            ∑ S ∈ S1set ∪ S2set, ψS S * ∑ p ∈ S, if S.erase p = R then removeSign S p else 0 := by
          rw [Finset.sum_union hdisj12]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [show (∑ S ∈ sector 2 1, ∑ m ∈ S.val, if S.val.erase m = R then removeSign S.val m * ψ S else 0) =
                  ∑ S ∈ sector 2 1, (fun X => ψS X * ∑ p ∈ X, if X.erase p = R then removeSign X p else 0) S.val from
                Finset.sum_congr rfl fun S _ => by
                  dsimp only; rw [Finset.mul_sum, hψS_eq]; apply Finset.sum_congr rfl; intro _ _; split_ifs <;> ring]
            exact sum_sector_eq_set 2 1 (by omega) (fun X => ψS X * ∑ p ∈ X, if X.erase p = R then removeSign X p else 0)
          · rw [show (∑ S ∈ sector 2 2, ∑ m ∈ S.val, if S.val.erase m = R then removeSign S.val m * ψ S else 0) =
                  ∑ S ∈ sector 2 2, (fun X => ψS X * ∑ p ∈ X, if X.erase p = R then removeSign X p else 0) S.val from
                Finset.sum_congr rfl fun S _ => by
                  dsimp only; rw [Finset.mul_sum, hψS_eq]; apply Finset.sum_congr rfl; intro _ _; split_ifs <;> ring]
            exact sum_sector_eq_set 2 2 le_rfl (fun X => ψS X * ∑ p ∈ X, if X.erase p = R then removeSign X p else 0)
        rw [h0, add_assoc, h12]
      -- Swap `R0`, `R1`, `T2` sums against `S1set ∪ S2set`!
      have hsum_R0 : ∑ i : Fin 7, φ i ^ 2 =
          ψ0 * (∑ i : Fin 7, φ i) +
          ∑ S ∈ S1set ∪ S2set, ψS S * ∑ i : Fin 7, (sgnS0R i * ∑ p ∈ S, if S.erase p = r0Of i then removeSign S p else 0) * φ i := by
        have hstep : ∀ i : Fin 7, φ i = sgnS0R i * (sgnS0R i * ψ0 +
            ∑ S ∈ S1set ∪ S2set, ψS S * ∑ p ∈ S, if S.erase p = r0Of i then removeSign S p else 0) := by
          intro i; simp only [φ]; apply congrArg (sgnS0R i * ·)
          have hmem : r0Of i ∈ Rsector 0 := by
            rw [r0Of_eq_mkR0]; exact mkR0_mem_R0 (by rw [s0At_eq_s0Nats i]; fin_cases i <;> decide)
          rw [hann_eq (r0Of i) (Finset.mem_union_left _ hmem), ite_eq_left hmem]
          refine congrArg₂ (· + ·) ?_ rfl
          rw [Finset.sum_eq_single i]
          · simp [sgnS0R]
          · intro j _ hne; apply ite_eq_right; intro he
            have : s0Mode j = s0Mode i := by
              by_contra hms
              have hm : s0Mode j ∈ r0Of i := Finset.mem_erase.mpr ⟨hms, s0Mode_mem j⟩
              rw [← he] at hm; exact Finset.notMem_erase _ _ hm
            exact hne (s0Mode_inj this)
          · intro h; exact absurd (Finset.mem_univ i) h
        calc ∑ i : Fin 7, φ i ^ 2
            = ∑ i : Fin 7, φ i * (sgnS0R i * (sgnS0R i * ψ0 +
                ∑ S ∈ S1set ∪ S2set, ψS S * ∑ p ∈ S, if S.erase p = r0Of i then removeSign S p else 0)) := by
              apply Finset.sum_congr rfl; intro i _; rw [sq, ← hstep i]
          _ = ∑ i : Fin 7, (ψ0 * φ i + ∑ S ∈ S1set ∪ S2set,
                ψS S * ((sgnS0R i * ∑ p ∈ S, if S.erase p = r0Of i then removeSign S p else 0) * φ i)) := by
              apply Finset.sum_congr rfl; intro i _
              have hs := sgnS0R_sq i
              rw [mul_add, mul_add]
              refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
              · calc φ i * (sgnS0R i * (sgnS0R i * ψ0)) = (sgnS0R i ^ 2) * (ψ0 * φ i) := by ring
                  _ = ψ0 * φ i := by rw [hs, one_mul]
              · rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      have hsum_R1 : ∑ R ∈ Rsector 1, annihilate ψ R ^ 2 =
          ∑ S ∈ S1set ∪ S2set, ψS S * ∑ p ∈ S.filter (fun p => (S.erase p \ fermiSea).card = 1),
            removeSign S p * (phat (S.erase p) + η (S.erase p)) := by
        have hrew : ∑ R ∈ Rsector 1, annihilate ψ R ^ 2 =
            ∑ R ∈ Rsector 1, annihilate ψ R * ∑ S ∈ S1set ∪ S2set,
              ψS S * ∑ p ∈ S, if S.erase p = R then removeSign S p else 0 := by
          apply Finset.sum_congr rfl; intro R hR
          rw [sq]; refine congrArg (annihilate ψ R * ·) ?_
          rw [hann_eq R (Finset.mem_union_right _ hR)]
          have hnot0 : R ∉ Rsector 0 := by
            intro h0; simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hR; omega
          simp [hnot0]
        rw [hrew]
        calc _ = ∑ S ∈ S1set ∪ S2set, ψS S * ∑ p ∈ S,
                ∑ R ∈ Rsector 1, if S.erase p = R then removeSign S p * annihilate ψ R else 0 := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S _
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
              apply Finset.sum_congr rfl; intro R _; split_ifs <;> ring
          _ = _ := by
              apply Finset.sum_congr rfl; intro S hS
              have hsc : S.card = 7 := by rcases Finset.mem_union.mp hS with h | h <;> exact (Finset.mem_filter.mp h).2.1
              refine congrArg (ψS S * ·) ?_; rw [Finset.sum_filter]
              apply Finset.sum_congr rfl; intro p hp
              have hmem : S.erase p ∈ Rsector 1 ↔ (S.erase p \ fermiSea).card = 1 := by
                simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_erase_of_mem hp, hsc, true_and]
              rw [Finset.sum_ite_eq]; by_cases h1 : (S.erase p \ fermiSea).card = 1
              · rw [ite_eq_left h1, ite_eq_left (hmem.mpr h1)]; simp [η]
              · rw [ite_eq_right h1, ite_eq_right (mt hmem.mp h1)]
      have hsum_T2 : ∑ T ∈ Tsector 2, uhat T * createHole 2 ψ T =
          ∑ S ∈ S2set, ψS S * ∑ p ∈ fermiSea \ S, removeSign (insert p S) p * uhat (insert p S) := by
        calc ∑ T ∈ Tsector 2, uhat T * createHole 2 ψ T
            = ∑ T ∈ Tsector 2, ∑ S ∈ sector 2 2, ψ S * ∑ p ∈ fermiSea \ S.val,
                if insert p S.val = T then removeSign T p * uhat T else 0 := by
              apply Finset.sum_congr rfl; intro T _; unfold createHole; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro S _; rw [Finset.mul_sum, Finset.mul_sum]
              have hfilt : fermiSea \ S.val = fermiSea.filter (fun p => p ∉ S.val) := by ext; simp
              rw [hfilt, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp_all <;> ring
          _ = ∑ S ∈ sector 2 2, ψ S * ∑ p ∈ fermiSea \ S.val,
                ∑ T ∈ Tsector 2, if insert p S.val = T then removeSign T p * uhat T else 0 := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S _
              simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
          _ = _ := by
              rw [show (∑ S ∈ sector 2 2, ψ S * ∑ p ∈ fermiSea \ S.val,
                    ∑ T ∈ Tsector 2, if insert p S.val = T then removeSign T p * uhat T else 0) =
                  ∑ S ∈ sector 2 2, ψS S.val * ∑ p ∈ fermiSea \ S.val, removeSign (insert p S.val) p * uhat (insert p S.val) from
                Finset.sum_congr rfl fun S hS => by
                  have hSc : S.val.card = 7 := S.property.1.trans fermiSea_card
                  have hSx : (S.val \ fermiSea).card = 2 := (Finset.mem_filter.mp hS).2
                  rw [hψS_eq]; apply congrArg (ψ S * ·); apply Finset.sum_congr rfl; intro p hp
                  have hpf := (Finset.mem_sdiff.mp hp).1; have hpn := (Finset.mem_sdiff.mp hp).2
                  have hTm : insert p S.val ∈ Tsector 2 := by
                    simp only [Tsector, Finset.mem_filter, Finset.mem_univ, true_and]
                    refine ⟨by rw [Finset.card_insert_of_notMem hpn, hSc], ?_⟩
                    have hsd : (insert p S.val) \ fermiSea = S.val \ fermiSea := by
                      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hx, hn⟩ <;> [exact absurd hpf hn; exact ⟨hx, hn⟩]
                      · rintro ⟨hx, hn⟩; exact ⟨Or.inr hx, hn⟩
                    rw [hsd, hSx]
                  rw [Finset.sum_ite_eq]; simp [hTm]]
              exact sum_sector_eq_set 2 2 le_rfl (fun X => ψS X * ∑ p ∈ fermiSea \ X, removeSign (insert p X) p * uhat (insert p X))
      rw [hsum_R0, hsum_R1, hsum_T2]
      have hAB_sum : ∑ S ∈ S1set ∪ S2set, ψS S * (A S + B S) =
          (∑ S ∈ S1set ∪ S2set, ψS S * ∑ i : Fin 7, (sgnS0R i * ∑ p ∈ S, if S.erase p = r0Of i then removeSign S p else 0) * φ i) +
          (∑ S ∈ S1set ∪ S2set, ψS S * ∑ p ∈ S.filter (fun p => (S.erase p \ fermiSea).card = 1),
            removeSign S p * (phat (S.erase p) + η (S.erase p))) -
          (∑ S ∈ S2set, ψS S * ∑ p ∈ fermiSea \ S, removeSign (insert p S) p * uhat (insert p S)) := by
        rw [Finset.sum_union hdisj12, Finset.sum_union hdisj12, Finset.sum_union hdisj12]
        have hS1_match : ∀ S ∈ S1set,
            A S + B S =
            (∑ i : Fin 7, (sgnS0R i * ∑ p ∈ S, if S.erase p = r0Of i then removeSign S p else 0) * φ i) +
            (∑ p ∈ S.filter (fun p => (S.erase p \ fermiSea).card = 1), removeSign S p * (phat (S.erase p) + η (S.erase p))) := by
          intro S hS
          have hx1 : (S \ fermiSea).card = 1 := (Finset.mem_filter.mp hS).2.2
          have hSc : S.card = 7 := (Finset.mem_filter.mp hS).2.1
          simp only [A, hx1, ite_true, B, s1N1Fun, phat, mul_add, Finset.sum_add_distrib]
          rw [show (∑ i : Fin 7, sgnS0R i * (∑ m ∈ S, removeSign S m * if S.erase m = r0Of i then 1 else pVal (r0Of i, S.erase m)) * φ i) =
              (∑ i : Fin 7, sgnS0R i * (∑ m ∈ S, if S.erase m = r0Of i then removeSign S m else 0) * φ i) +
              (∑ i : Fin 7, sgnS0R i * (∑ m ∈ S, if S.erase m ≠ r0Of i then removeSign S m * pVal (r0Of i, S.erase m) else 0) * φ i) by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
            rw [← add_mul, ← mul_add, ← Finset.sum_add_distrib]
            exact congrArg (fun x => sgnS0R i * x * φ i) (Finset.sum_congr rfl fun m _ => by by_cases h : S.erase m = r0Of i <;> simp [h])]
          have htail : ∑ i : Fin 7, sgnS0R i * (∑ m ∈ S, if S.erase m ≠ r0Of i then removeSign S m * pVal (r0Of i, S.erase m) else 0) * φ i =
              ∑ p ∈ S.filter (fun p => (S.erase p \ fermiSea).card = 1), removeSign S p * ∑ i : Fin 7, sgnS0R i * pVal (r0Of i, S.erase p) * φ i := by
            calc _ = ∑ m ∈ S, ∑ i : Fin 7, if S.erase m ≠ r0Of i then removeSign S m * (sgnS0R i * pVal (r0Of i, S.erase m) * φ i) else 0 := by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
              _ = ∑ p ∈ S.filter (fun p => (S.erase p \ fermiSea).card = 1), removeSign S p * ∑ i : Fin 7, sgnS0R i * pVal (r0Of i, S.erase p) * φ i := by
                  rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro m hm
                  by_cases hm1 : (S.erase m \ fermiSea).card = 1
                  · rw [ite_eq_left hm1, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
                    have hne : S.erase m ≠ r0Of i := by
                      intro he; rw [he] at hm1
                      have : (r0Of i \ fermiSea).card = 0 := by
                        rw [r0Of, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _), Finset.card_empty]
                      omega
                    simp [hne]
                  · rw [ite_eq_right hm1]; apply Finset.sum_eq_zero; intro i _
                    split_ifs with hne
                    · -- `S.erase m` is in `Rsector 0` since `S ∈ S1set` and `(S.erase m \ fermiSea).card ≠ 1`!
                      have h0 : (S.erase m \ fermiSea).card = 0 := by
                        have hsub : S.erase m \ fermiSea ⊆ S \ fermiSea := Finset.sdiff_subset_sdiff (Finset.erase_subset m S) le_rfl
                        have := Finset.card_le_card hsub; rw [hx1] at this; omega
                      have hzero : pFun (r0Of i, S.erase m) = 0 := by
                        unfold pFun tabP multiTab2; rw [evalEquiv2_sum]; apply Finset.sum_eq_zero; intro j _
                        apply evalEquiv2_single_zero; rintro g ⟨_, hg2⟩
                        have hm2 := p_rep_mem2 j
                        have hcard1 : (actS g (S.erase m) \ fermiSea).card = 0 := by
                          rw [← actS_fermiSea g, ← actS_sdiff, actS_card, h0]
                        rw [hg2] at hcard1
                        simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hm2
                        exact absurd (hcard1.symm.trans hm2.2) (by decide)
                      simp [pVal, hzero]
                    · rfl
          rw [htail]; ring
        have hS2_match : ∀ S ∈ S2set,
            A S + B S =
            (∑ i : Fin 7, (sgnS0R i * ∑ p ∈ S, if S.erase p = r0Of i then removeSign S p else 0) * φ i) +
            (∑ p ∈ S.filter (fun p => (S.erase p \ fermiSea).card = 1), removeSign S p * (phat (S.erase p) + η (S.erase p))) -
            (∑ p ∈ fermiSea \ S, removeSign (insert p S) p * uhat (insert p S)) := by
          intro S hS
          have hx2 : (S \ fermiSea).card = 2 := (Finset.mem_filter.mp hS).2.2
          have hno0 : ∀ i : Fin 7, ∀ p ∈ S, S.erase p ≠ r0Of i := by
            intro i p _ he
            have hge : 1 ≤ (S.erase p \ fermiSea).card := by
              have h1 := Finset.card_sdiff_add_card_inter (S \ fermiSea) {p}
              have hsd : S.erase p \ fermiSea = (S \ fermiSea).erase p := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
                exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ⟨h2, h3⟩⟩, fun ⟨h1, ⟨h2, h3⟩⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
              rw [hsd]
              by_cases hpm : p ∈ S \ fermiSea
              · rw [Finset.card_erase_of_mem hpm, hx2]
              · rw [Finset.erase_eq_of_notMem hpm, hx2]; omega
            rw [he, r0Of, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _), Finset.card_empty] at hge; omega
          have h0z : ∑ i : Fin 7, (sgnS0R i * ∑ p ∈ S, if S.erase p = r0Of i then removeSign S p else 0) * φ i = 0 :=
            Finset.sum_eq_zero fun i _ => by
              rw [Finset.sum_eq_zero fun p hp => ite_eq_right (hno0 i p hp)]; ring
          have hfilt_eq : S.filter (fun p => (S.erase p \ fermiSea).card = 1) = S \ fermiSea := by
            ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨hpS, h1⟩; refine ⟨hpS, fun hf => ?_⟩
              have hsd : S.erase p \ fermiSea = S \ fermiSea := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
                exact ⟨fun ⟨⟨_, hx⟩, hn⟩ => ⟨hx, hn⟩, fun ⟨hx, hn⟩ => ⟨⟨fun h => hn (h ▸ hf), hx⟩, hn⟩⟩
              rw [hsd, hx2] at h1; omega
            · rintro ⟨hpS, hnf⟩; refine ⟨hpS, ?_⟩
              have hsd : S.erase p \ fermiSea = (S \ fermiSea).erase p := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
                exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ⟨h2, h3⟩⟩, fun ⟨h1, ⟨h2, h3⟩⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
              rw [hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hpS, hnf⟩), hx2]
          simp only [A, hx2, show (2 : ℕ) ≠ 1 by omega, ite_false, B, s2N2Fun, phat, uhat, h0z, zero_add, hfilt_eq,
            mul_add, Finset.sum_add_distrib]
          have ht1 : ∑ i : Fin 7, sgnS0R i * (∑ q ∈ S \ fermiSea, removeSign S q * pVal (r0Of i, S.erase q)) * φ i =
              ∑ p ∈ S \ fermiSea, removeSign S p * ∑ i : Fin 7, sgnS0R i * pVal (r0Of i, S.erase p) * φ i := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring
          have ht2 : ∑ i : Fin 7, sgnS0R i * ((∑ p ∈ fermiSea \ S, removeSign (insert p S) p * u0Val (insert p S)) * e0R i) * φ i =
              ∑ p ∈ fermiSea \ S, removeSign (insert p S) p * (u0Val (insert p S) * ∑ i : Fin 7, (sgnS0R i * e0R i) * φ i) := by
            rw [show (∑ i : Fin 7, sgnS0R i * ((∑ p ∈ fermiSea \ S, removeSign (insert p S) p * u0Val (insert p S)) * e0R i) * φ i) =
                  ∑ i : Fin 7, ∑ p ∈ fermiSea \ S, sgnS0R i * (removeSign (insert p S) p * u0Val (insert p S) * e0R i) * φ i from
                Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          have hsub : ∀ i : Fin 7, sgnS0R i * ((∑ q ∈ S \ fermiSea, removeSign S q * pVal (r0Of i, S.erase q)) -
              (∑ p ∈ fermiSea \ S, removeSign (insert p S) p * u0Val (insert p S)) * e0R i) * φ i =
              sgnS0R i * (∑ q ∈ S \ fermiSea, removeSign S q * pVal (r0Of i, S.erase q)) * φ i -
              sgnS0R i * ((∑ p ∈ fermiSea \ S, removeSign (insert p S) p * u0Val (insert p S)) * e0R i) * φ i :=
            fun _ => by ring
          simp_rw [hsub, Finset.sum_sub_distrib, ht1, ht2]; ring
        have he1 : ∑ S ∈ S1set, ψS S * (A S + B S) =
            (∑ S ∈ S1set, ψS S * ∑ i : Fin 7, (sgnS0R i * ∑ p ∈ S, if S.erase p = r0Of i then removeSign S p else 0) * φ i) +
            (∑ S ∈ S1set, ψS S * ∑ p ∈ S.filter (fun p => (S.erase p \ fermiSea).card = 1), removeSign S p * (phat (S.erase p) + η (S.erase p))) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro S hS; rw [hS1_match S hS]; ring
        have he2 : ∑ S ∈ S2set, ψS S * (A S + B S) =
            (∑ S ∈ S2set, ψS S * ∑ i : Fin 7, (sgnS0R i * ∑ p ∈ S, if S.erase p = r0Of i then removeSign S p else 0) * φ i) +
            (∑ S ∈ S2set, ψS S * ∑ p ∈ S.filter (fun p => (S.erase p \ fermiSea).card = 1), removeSign S p * (phat (S.erase p) + η (S.erase p))) -
            (∑ S ∈ S2set, ψS S * ∑ p ∈ fermiSea \ S, removeSign (insert p S) p * uhat (insert p S)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro S hS; rw [hS2_match S hS]; ring
        rw [he1, he2]; ring
      rw [hAB_sum]; ring
    -- Complete the square on `ψ0`, every `S ∈ S1set ∪ S2set`, and `η`!
    have hD_eq : ∀ S ∈ S1set ∪ S2set,
        ((kineticEnergy S : ℝ) - lam - (if (S \ fermiSea).card = 1 then 0 else 7 * c0)) = c0 / alphaS S := by
      intro S hS
      have hsc : S.card = fermiSea.card := by rcases Finset.mem_union.mp hS with h | h <;> exact (Finset.mem_filter.mp h).2.1.trans fermiSea_card.symm
      have hkn : (0 : ℝ) ≤ (kineticEnergy S : ℝ) := by exact_mod_cast kineticEnergy_nonneg hsc
      unfold alphaS; split_ifs
      · field_simp [show (kineticEnergy S : ℝ) + 179 / 100 ≠ 0 by linarith, show c0 ≠ 0 by norm_num [c0]]
        simp only [lam]; ring
      · field_simp [show (kineticEnergy S : ℝ) + 919 / 1100 ≠ 0 by linarith, show c0 ≠ 0 by norm_num [c0]]
        simp only [lam, c0]; ring
    have hS_sq : ∀ S ∈ S1set ∪ S2set,
        (c0 / alphaS S) * ψS S ^ 2 - 2 * c0 * ψS S * (A S + B S) ≥
        -c0 * alphaS S * (A S + B S) ^ 2 := by
      intro S hS
      have hsc : S.card = fermiSea.card := by rcases Finset.mem_union.mp hS with h | h <;> exact (Finset.mem_filter.mp h).2.1.trans fermiSea_card.symm
      have ha : 0 < alphaS S := alphaS_pos hsc
      have hc : 0 < c0 := by norm_num [c0]
      have hnn : 0 ≤ (c0 / alphaS S) * (ψS S - alphaS S * (A S + B S)) ^ 2 :=
        mul_nonneg (div_pos hc ha).le (sq_nonneg _)
      have hid : (c0 / alphaS S) * (ψS S - alphaS S * (A S + B S)) ^ 2 =
          (c0 / alphaS S) * ψS S ^ 2 - 2 * c0 * ψS S * (A S + B S) + c0 * alphaS S * (A S + B S) ^ 2 := by
        field_simp [ne_of_gt ha]; ring
      linarith
    have hS_sum := Finset.sum_le_sum hS_sq
    have hψ0_sq : (-lam) * ψ0 ^ 2 - 2 * c0 * ψ0 * (∑ i : Fin 7, φ i) ≥
        -(c0 ^ 2 / (-lam)) * (∑ i : Fin 7, φ i) ^ 2 := by
      have hp : 0 < -lam := by norm_num [lam]
      have hnn : 0 ≤ (-lam) * (ψ0 - (c0 / (-lam)) * ∑ i : Fin 7, φ i) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
      have hid : (-lam) * (ψ0 - (c0 / (-lam)) * ∑ i : Fin 7, φ i) ^ 2 =
          (-lam) * ψ0 ^ 2 - 2 * c0 * ψ0 * (∑ i : Fin 7, φ i) + (c0 ^ 2 / (-lam)) * (∑ i : Fin 7, φ i) ^ 2 := by
        field_simp [ne_of_gt hp]; ring
      linarith
    have hcross : (∑ R ∈ Rsector 1, η R * phat R) -
        (∑ S ∈ S1set ∪ S2set, alphaS S * A S * B S) = ∑ R ∈ Rsector 1, η R * ρ R := by
      have hswap : ∑ S ∈ S1set ∪ S2set, alphaS S * A S * B S =
          ∑ R ∈ Rsector 1, η R * ∑ q ∈ Finset.univ.filter (fun q : Mode => q ∉ R ∧ (insert q R \ fermiSea).card ≤ 2),
            removeSign (insert q R) q * alphaS (insert q R) * A (insert q R) := by
        have h1 : ∀ S ∈ S1set ∪ S2set, alphaS S * A S * B S =
            ∑ p ∈ S.filter (fun p => (S.erase p \ fermiSea).card = 1),
              η (S.erase p) * (removeSign S p * alphaS S * A S) := fun S _ => by
          simp only [B, Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
        rw [Finset.sum_congr rfl h1]
        have hsig1 := Finset.sum_sigma' (S1set ∪ S2set) (fun s => s.filter (fun p => (s.erase p \ fermiSea).card = 1))
          (fun s p => η (s.erase p) * (removeSign s p * alphaS s * A s))
        have hsig2 := Finset.sum_sigma' (Rsector 1) (fun R => Finset.univ.filter (fun q : Mode => q ∉ R ∧ (insert q R \ fermiSea).card ≤ 2))
          (fun R q => η R * (removeSign (insert q R) q * alphaS (insert q R) * A (insert q R)))
        rw [hsig1]
        simp_rw [Finset.mul_sum]
        rw [hsig2]
        apply Finset.sum_bij (fun ⟨s, p⟩ _ => ⟨s.erase p, p⟩)
        · rintro ⟨s, p⟩ hsp
          simp only [Finset.mem_sigma, Finset.mem_union, S1set, S2set, Finset.mem_filter, Finset.mem_univ, true_and, Rsector] at hsp ⊢
          have hsc : s.card = 7 := hsp.1.elim And.left And.left
          have hle : (s \ fermiSea).card ≤ 2 := by rcases hsp.1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          exact ⟨⟨by rw [Finset.card_erase_of_mem hsp.2.1, hsc], hsp.2.2⟩, Finset.notMem_erase p s, by rwa [Finset.insert_erase hsp.2.1]⟩
        · rintro ⟨s1, p1⟩ h1 ⟨s2, p2⟩ h2 heq
          simp only [Finset.mem_sigma, Finset.mem_filter] at h1 h2
          rcases Sigma.mk.inj heq with ⟨he1, he2⟩
          have hp : p1 = p2 := eq_of_heq he2; subst hp
          have hs : s1 = s2 := by have := congrArg (insert p1) he1; rwa [Finset.insert_erase h1.2.1, Finset.insert_erase h2.2.1] at this
          exact Sigma.ext hs HEq.rfl
        · rintro ⟨r, q⟩ hrq
          simp only [Finset.mem_sigma, Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at hrq
          have hsc : (insert q r).card = 7 := by rw [Finset.card_insert_of_notMem hrq.2.1, hrq.1.1]
          have hge : 1 ≤ (insert q r \ fermiSea).card := by
            rw [← hrq.1.2]; exact Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_insert q r) le_rfl)
          refine ⟨⟨insert q r, q⟩, ?_, by simp [Finset.erase_insert hrq.2.1]⟩
          simp only [Finset.mem_sigma, Finset.mem_union, S1set, S2set, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, Finset.mem_insert_self q r, by rw [Finset.erase_insert hrq.2.1]; exact hrq.1.2⟩
        · rintro ⟨s, p⟩ hsp; simp only [Finset.mem_sigma, Finset.mem_filter] at hsp
          rw [Finset.insert_erase hsp.2.1]
      rw [hswap, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro R _
      simp only [phat, ρ, rhoTrueFun, A, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [show (∑ y : Fin 7, ∑ x ∈ Finset.univ.filter (fun q : Mode => q ∉ R ∧ (insert q R \ fermiSea).card ≤ 2),
              η R * (removeSign (insert x R) x * alphaS (insert x R) *
                ((if (insert x R \ fermiSea).card = 1 then s1N1Fun (insert x R) y else s2N2Fun (insert x R) y) * φ y))) =
            η R * ∑ y : Fin 7, ∑ x ∈ Finset.univ.filter (fun q : Mode => q ∉ R ∧ (insert q R \ fermiSea).card ≤ 2),
              removeSign (insert x R) x * alphaS (insert x R) *
                ((if (insert x R \ fermiSea).card = 1 then s1N1Fun (insert x R) y else s2N2Fun (insert x R) y) * φ y) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; rw [Finset.mul_sum]]
      rw [← Finset.mul_sum, ← mul_sub]
      apply congrArg (η R * ·)
      apply congrArg (fun x => (∑ i : Fin 7, sgnS0R i * pVal (r0Of i, R) * φ i) - x)
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro q _; ring
    have hQ1 : c0 * (∑ R ∈ Rsector 1, η R ^ 2) - c0 * (∑ S ∈ S1set ∪ S2set, alphaS S * B S ^ 2) ≥
        c0 * eps * ∑ R ∈ Rsector 1, η R ^ 2 := by
      have h := Q1_eta_lower η (fun r hr => r1W_all hr)
      have hc : 0 < c0 := by norm_num [c0]
      simp only [eps]; nlinarith
    have hη_sq : c0 * eps * (∑ R ∈ Rsector 1, η R ^ 2) + 2 * c0 * (∑ R ∈ Rsector 1, η R * ρ R) ≥
        -(c0 / eps) * ∑ R ∈ Rsector 1, ρ R ^ 2 := by
      have he : 0 < eps := by norm_num [eps]
      have hc : 0 < c0 := by norm_num [c0]
      have hnn : 0 ≤ c0 * eps * ∑ R ∈ Rsector 1, (η R + ρ R / eps) ^ 2 :=
        mul_nonneg (mul_pos hc he).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hid : c0 * eps * ∑ R ∈ Rsector 1, (η R + ρ R / eps) ^ 2 =
          c0 * eps * (∑ R ∈ Rsector 1, η R ^ 2) + 2 * c0 * (∑ R ∈ Rsector 1, η R * ρ R) +
          (c0 / eps) * ∑ R ∈ Rsector 1, ρ R ^ 2 := by
        have : ∀ R, c0 * eps * (η R + ρ R / eps) ^ 2 =
            c0 * eps * η R ^ 2 + 2 * c0 * (η R * ρ R) + (c0 / eps) * ρ R ^ 2 := fun R => by
          field_simp [ne_of_gt he]; ring
        rw [Finset.mul_sum]; simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hρ_bnd : ∑ R ∈ Rsector 1, ρ R ^ 2 ≤
        (100001 / 100000 : ℝ) * (∑ R ∈ Rsector 1, ρtab R ^ 2) +
        (100001 * 7 * 256 * 420 : ℝ) / 10 ^ 24 * ∑ i : Fin 7, φ i ^ 2 := by
      have hpt : ∀ R ∈ Rsector 1,
          ρ R ^ 2 ≤ (100001 / 100000 : ℝ) * ρtab R ^ 2 + (100001 * 7 * 256 : ℝ) / 10 ^ 24 * ∑ i : Fin 7, φ i ^ 2 := by
        intro R hR
        set dR : ℝ := ρ R - ρtab R
        have hd_sq : dR ^ 2 ≤ 7 * δ ^ 2 * ∑ i : Fin 7, φ i ^ 2 := by
          have habs : |dR| ≤ ∑ i : Fin 7, δ * |φ i| := by
            have : dR = ∑ i : Fin 7, (rhoTrueFun R i - rhoTabVal R i) * φ i := by
              simp only [dR, ρ, ρtab, ← Finset.sum_sub_distrib, sub_mul]
            rw [this]
            calc |∑ i : Fin 7, (rhoTrueFun R i - rhoTabVal R i) * φ i|
                ≤ ∑ i : Fin 7, |(rhoTrueFun R i - rhoTabVal R i) * φ i| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i : Fin 7, δ * |φ i| := Finset.sum_le_sum fun i _ => by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (rho_err_bound hR i) (abs_nonneg _)
          have h1 : dR ^ 2 ≤ (∑ i : Fin 7, δ * |φ i|) ^ 2 := by
            rw [← sq_abs dR]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          have h2 : (∑ i : Fin 7, δ * |φ i|) ^ 2 ≤ (∑ _i : Fin 7, δ ^ 2) * (∑ i : Fin 7, |φ i| ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          simp_rw [sq_abs] at h2
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h2
          exact (h1.trans h2).trans (by ring_nf; rfl)
        have hsplit : (ρtab R + dR) ^ 2 ≤ (100001 / 100000 : ℝ) * ρtab R ^ 2 + 100001 * dR ^ 2 := by
          have hnn : 0 ≤ (ρtab R - 100000 * dR) ^ 2 / 100000 := by positivity
          linarith
        have : ρ R = ρtab R + dR := by simp [dR]
        rw [this]
        have hconst : (100001 * 7 * 256 : ℝ) / 10 ^ 24 = 100001 * (7 * δ ^ 2) := by simp only [δ]; norm_num
        have hsc := mul_le_mul_of_nonneg_left hd_sq (by norm_num : (0 : ℝ) ≤ 100001)
        rw [hconst, mul_assoc]; exact hsplit.trans (add_le_add le_rfl hsc)
      calc _ ≤ ∑ R ∈ Rsector 1, ((100001 / 100000 : ℝ) * ρtab R ^ 2 + (100001 * 7 * 256 : ℝ) / 10 ^ 24 * ∑ i : Fin 7, φ i ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (100001 / 100000 : ℝ) * (∑ R ∈ Rsector 1, ρtab R ^ 2) +
            ((Rsector 1).card : ℝ) * ((100001 * 7 * 256 : ℝ) / 10 ^ 24 * ∑ i : Fin 7, φ i ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ = _ := by rw [Rsector1_card]; push_cast; ring
    -- Apply `fiveInv_sum_of_equiv` to all 5 sums!
    have hfi_p : ∑ R ∈ Rsector 1, phat R ^ 2 = fiveInvQuad pBktR φ / 10 ^ 8 := by
      rw [show (∑ R ∈ Rsector 1, phat R ^ 2) = ∑ R ∈ Rsector 1, fiveInvQuad (fiveInvOf (fun i => sgnS0R i * pVal (r0Of i, R))) φ from
        fiveInv_sum_of_equiv (Rsector 1) actS (fun g r hr => actS_mem_Rsector g hr) actS_inv_right actS_injective
          (fun r i => sgnS0R i * pVal (r0Of i, r)) φ
          (fun g r _ => ⟨chi g * permSign g r, by rw [mul_pow, chi_sq, permSign_sq, one_mul], fun i => by
            rw [sgnS0R_equiv g i, ← r0Of_actS g i, pVal_equiv]
            have hp := permSign_sq g (r0Of i)
            set p0 := permSign g (r0Of i)
            set cg := chi g
            set pr := permSign g r
            set sr := sgnS0R i
            set pv := pVal (r0Of i, r)
            have ht1 : cg * p0 * sr * (p0 * pr * pv) = p0 ^ 2 * (cg * pr * (sr * pv)) := by ring
            rw [ht1, hp, one_mul]⟩)]
      exact bucket_p_eq φ
    have hfi_u : ∑ T ∈ Tsector 2, uhat T ^ 2 = fiveInvQuad uBktR φ / 10 ^ 14 := by
      have hrew : ∀ T, uhat T = ∑ i : Fin 7, (u0Val T * (sgnS0R i * e0R i)) * φ i := fun T => by
        simp only [uhat, Finset.mul_sum, mul_assoc]
      simp_rw [hrew]
      rw [fiveInv_sum_of_equiv (Tsector 2) actS (fun g t ht => actS_mem_Tsector g ht) actS_inv_right actS_injective
          (fun t i => u0Val t * (sgnS0R i * e0R i)) φ
          (fun g t _ => ⟨chi g * permSign g t, by rw [mul_pow, chi_sq, permSign_sq, one_mul], fun i => by
            rw [u0Val_equiv, sgnS0R_mul_e0R_inv]; ring⟩)]
      exact bucket_u_eq φ
    have hfi_s1 : c0 * ∑ S ∈ S1set, alphaS S * A S ^ 2 =
        ∑ K ∈ ([2, 4, 6, 8] : List ℕ).toFinset, c0 ^ 2 * (100 / (100 * (K : ℝ) + 179)) / 10 ^ 8 * fiveInvQuad (s1BktR K) φ := by
      have hrew : ∀ S ∈ S1set, A S = ∑ i : Fin 7, s1N1Fun S i * φ i := fun S hS => by
        simp only [A, (Finset.mem_filter.mp hS).2.2, ite_true]
      have hinv1 : ∑ S ∈ S1set, alphaS S * (∑ i : Fin 7, s1N1Fun S i * φ i) ^ 2 =
          ∑ S ∈ S1set, alphaS S * fiveInvQuad (fiveInvOf (s1N1Fun S)) φ := by
        -- Use `fiveInv_avg_eq` directly inside `S1set` (so `alphaS` stays inside!)
        have h48 : (48 : ℝ) * ∑ S ∈ S1set, alphaS S * (∑ i : Fin 7, s1N1Fun S i * φ i) ^ 2 =
            48 * ∑ S ∈ S1set, alphaS S * fiveInvQuad (fiveInvOf (s1N1Fun S)) φ := by
          calc _ = ∑ g : Fin 48, ∑ S ∈ S1set, alphaS S * (∑ i : Fin 7, s1N1Fun S i * φ i) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
            _ = ∑ g : Fin 48, ∑ S ∈ S1set, alphaS (actS g S) * (∑ i : Fin 7, s1N1Fun (actS g S) i * φ i) ^ 2 := by
                  apply Finset.sum_congr rfl; intro g _; symm
                  apply Finset.sum_bij (fun S _ => actS g S)
                  · intro S hS; exact actS_mem_S1set g hS
                  · intro a _ b _ h; exact actS_injective g h
                  · intro y hy; exact ⟨actS (ohInv g) y, actS_mem_S1set (ohInv g) hy, actS_inv_right g y⟩
                  · intro _ _; rfl
            _ = ∑ S ∈ S1set, alphaS S * ∑ g : Fin 48, (∑ i : Fin 7, s1N1Fun S i * φ (permS0 g i)) ^ 2 := by
                  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S _
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _
                  rw [alphaS_inv]; apply congrArg (alphaS S * ·)
                  rw [(Equiv.sum_comp (permS0Equiv g) (fun i => s1N1Fun (actS g S) i * φ i)).symm]
                  dsimp [permS0Equiv]
                  simp_rw [s1N1Fun_equiv, mul_assoc]
                  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, mul_pow, chi_sq, permSign_sq, one_mul, one_mul]
            _ = ∑ S ∈ S1set, alphaS S * (48 * fiveInvQuad (fiveInvOf (s1N1Fun S)) φ) := by
                  apply Finset.sum_congr rfl; intro S _; rw [fiveInv_avg_eq]
            _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
        linarith
      calc c0 * ∑ S ∈ S1set, alphaS S * A S ^ 2
          = c0 * ∑ S ∈ S1set, alphaS S * (∑ i : Fin 7, s1N1Fun S i * φ i) ^ 2 :=
            congrArg (c0 * ·) (Finset.sum_congr rfl fun S hS => by rw [hrew S hS])
        _ = c0 * ∑ S ∈ S1set, alphaS S * fiveInvQuad (fiveInvOf (s1N1Fun S)) φ := by rw [hinv1]
        _ = _ := bucket_s1_eq_clean φ
    have hfi_s2 : c0 * ∑ S ∈ S2set, alphaS S * A S ^ 2 =
        ∑ K ∈ ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] : List ℕ).toFinset, c0 ^ 2 * (1100 / (1100 * (K : ℝ) + 919)) / 10 ^ 14 * fiveInvQuad (s2BktR K) φ := by
      have hrew : ∀ S ∈ S2set, A S = ∑ i : Fin 7, s2N2Fun S i * φ i := fun S hS => by
        simp only [A, (Finset.mem_filter.mp hS).2.2, show (2 : ℕ) ≠ 1 by omega, ite_false]
      have hinv2 : ∑ S ∈ S2set, alphaS S * (∑ i : Fin 7, s2N2Fun S i * φ i) ^ 2 =
          ∑ S ∈ S2set, alphaS S * fiveInvQuad (fiveInvOf (s2N2Fun S)) φ := by
        have h48 : (48 : ℝ) * ∑ S ∈ S2set, alphaS S * (∑ i : Fin 7, s2N2Fun S i * φ i) ^ 2 =
            48 * ∑ S ∈ S2set, alphaS S * fiveInvQuad (fiveInvOf (s2N2Fun S)) φ := by
          calc _ = ∑ g : Fin 48, ∑ S ∈ S2set, alphaS S * (∑ i : Fin 7, s2N2Fun S i * φ i) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
            _ = ∑ g : Fin 48, ∑ S ∈ S2set, alphaS (actS g S) * (∑ i : Fin 7, s2N2Fun (actS g S) i * φ i) ^ 2 := by
                  apply Finset.sum_congr rfl; intro g _; symm
                  apply Finset.sum_bij (fun S _ => actS g S)
                  · intro S hS; exact actS_mem_S2set g hS
                  · intro a _ b _ h; exact actS_injective g h
                  · intro y hy; exact ⟨actS (ohInv g) y, actS_mem_S2set (ohInv g) hy, actS_inv_right g y⟩
                  · intro _ _; rfl
            _ = ∑ S ∈ S2set, alphaS S * ∑ g : Fin 48, (∑ i : Fin 7, s2N2Fun S i * φ (permS0 g i)) ^ 2 := by
                  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S _
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _
                  rw [alphaS_inv]; apply congrArg (alphaS S * ·)
                  rw [(Equiv.sum_comp (permS0Equiv g) (fun i => s2N2Fun (actS g S) i * φ i)).symm]
                  dsimp [permS0Equiv]
                  simp_rw [s2N2Fun_equiv, mul_assoc]
                  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, mul_pow, chi_sq, permSign_sq, one_mul, one_mul]
            _ = ∑ S ∈ S2set, alphaS S * (48 * fiveInvQuad (fiveInvOf (s2N2Fun S)) φ) := by
                  apply Finset.sum_congr rfl; intro S _; rw [fiveInv_avg_eq]
            _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
        linarith
      calc c0 * ∑ S ∈ S2set, alphaS S * A S ^ 2
          = c0 * ∑ S ∈ S2set, alphaS S * (∑ i : Fin 7, s2N2Fun S i * φ i) ^ 2 :=
            congrArg (c0 * ·) (Finset.sum_congr rfl fun S hS => by rw [hrew S hS])
        _ = c0 * ∑ S ∈ S2set, alphaS S * fiveInvQuad (fiveInvOf (s2N2Fun S)) φ := by rw [hinv2]
        _ = _ := bucket_s2_eq φ
    have hfi_rho : ∑ R ∈ Rsector 1, ρtab R ^ 2 = fiveInvQuad rhoBktR φ / 10 ^ 24 := by
      rw [fiveInv_sum_of_equiv (Rsector 1) actS (fun g r hr => actS_mem_Rsector g hr) actS_inv_right actS_injective
          rhoTabVal φ (fun g r _ => ⟨chi g * permSign g r, by rw [mul_pow, chi_sq, permSign_sq, one_mul], fun i => rhoTabVal_equiv g r i⟩)]
      exact bucket_rho_eq φ
    -- Combine EVERYTHING into `fiveInv_psd`!
    have hkin_split : ∑ S : Truncation 2, (kineticEnergy S.val : ℝ) * ψ S ^ 2 =
        (∑ S ∈ S1set, (kineticEnergy S : ℝ) * ψS S ^ 2) + (∑ S ∈ S2set, (kineticEnergy S : ℝ) * ψS S ^ 2) := by
      rw [sum_trunc2_eq]
      change (kineticEnergy fermiSea : ℝ) * ψ0 ^ 2 + _ + _ = _
      rw [fermiSea_kinetic, Int.cast_zero, zero_mul, zero_add]
      rw [show (∑ S ∈ sector 2 1, (kineticEnergy S.val : ℝ) * ψ S ^ 2) =
            ∑ S ∈ sector 2 1, (fun X => (kineticEnergy X : ℝ) * ψS X ^ 2) S.val from
          Finset.sum_congr rfl fun S _ => by dsimp only; rw [hψS_eq],
          show (∑ S ∈ sector 2 2, (kineticEnergy S.val : ℝ) * ψ S ^ 2) =
            ∑ S ∈ sector 2 2, (fun X => (kineticEnergy X : ℝ) * ψS X ^ 2) S.val from
          Finset.sum_congr rfl fun S _ => by dsimp only; rw [hψS_eq]]
      exact congrArg₂ (· + ·)
        (sum_sector_eq_set 2 1 (by omega) (fun X => (kineticEnergy X : ℝ) * ψS X ^ 2))
        (sum_sector_eq_set 2 2 le_rfl (fun X => (kineticEnergy X : ℝ) * ψS X ^ 2))
    have hS_kin : (∑ S ∈ S1set, (kineticEnergy S : ℝ) * ψS S ^ 2) + (∑ S ∈ S2set, (kineticEnergy S : ℝ) * ψS S ^ 2) -
        7 * c0 * (∑ S ∈ S2set, ψS S ^ 2) - lam * ((∑ S ∈ S1set, ψS S ^ 2) + (∑ S ∈ S2set, ψS S ^ 2)) =
        ∑ S ∈ S1set ∪ S2set, (c0 / alphaS S) * ψS S ^ 2 := by
      rw [Finset.sum_union hdisj12]
      have h1 : ∀ S ∈ S1set, ((kineticEnergy S : ℝ) - lam) * ψS S ^ 2 = (c0 / alphaS S) * ψS S ^ 2 := fun S hS => by
        have := hD_eq S (Finset.mem_union_left _ hS)
        simp only [(Finset.mem_filter.mp hS).2.2, ite_true, sub_zero] at this; rw [this]
      have h2 : ∀ S ∈ S2set, ((kineticEnergy S : ℝ) - lam - 7 * c0) * ψS S ^ 2 = (c0 / alphaS S) * ψS S ^ 2 := fun S hS => by
        have := hD_eq S (Finset.mem_union_right _ hS)
        simp only [(Finset.mem_filter.mp hS).2.2, show (2 : ℕ) ≠ 1 by omega, ite_false] at this; rw [this]
      have h1' : ∑ S ∈ S1set, (c0 / alphaS S) * ψS S ^ 2 = ∑ S ∈ S1set, ((kineticEnergy S : ℝ) - lam) * ψS S ^ 2 :=
        Finset.sum_congr rfl fun S hS => (h1 S hS).symm
      have h2' : ∑ S ∈ S2set, (c0 / alphaS S) * ψS S ^ 2 = ∑ S ∈ S2set, ((kineticEnergy S : ℝ) - lam - 7 * c0) * ψS S ^ 2 :=
        Finset.sum_congr rfl fun S hS => (h2 S hS).symm
      rw [h1', h2']
      have hl : (∑ S ∈ S1set, ((kineticEnergy S : ℝ) - lam) * ψS S ^ 2) =
          (∑ S ∈ S1set, (kineticEnergy S : ℝ) * ψS S ^ 2) - lam * (∑ S ∈ S1set, ψS S ^ 2) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hr : (∑ S ∈ S2set, ((kineticEnergy S : ℝ) - lam - 7 * c0) * ψS S ^ 2) =
          (∑ S ∈ S2set, (kineticEnergy S : ℝ) * ψS S ^ 2) - lam * (∑ S ∈ S2set, ψS S ^ 2) - 7 * c0 * (∑ S ∈ S2set, ψS S ^ 2) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hl, hr]; ring
    have hsec_eq1 : ∑ S ∈ sector 2 1, ψ S ^ 2 = ∑ S ∈ S1set, ψS S ^ 2 := by
      rw [show (∑ S ∈ sector 2 1, ψ S ^ 2) = ∑ S ∈ sector 2 1, (fun X => ψS X ^ 2) S.val from
        Finset.sum_congr rfl fun S _ => by dsimp only; rw [hψS_eq]]
      exact sum_sector_eq_set 2 1 (by omega) (fun X => ψS X ^ 2)
    have hsec_eq2 : ∑ S ∈ sector 2 2, ψ S ^ 2 = ∑ S ∈ S2set, ψS S ^ 2 := by
      rw [show (∑ S ∈ sector 2 2, ψ S ^ 2) = ∑ S ∈ sector 2 2, (fun X => ψS X ^ 2) S.val from
        Finset.sum_congr rfl fun S _ => by dsimp only; rw [hψS_eq]]
      exact sum_sector_eq_set 2 2 le_rfl (fun X => ψS X ^ 2)
    have hAB_exp : ∑ S ∈ S1set ∪ S2set, alphaS S * (A S + B S) ^ 2 =
        (∑ S ∈ S1set, alphaS S * A S ^ 2) + (∑ S ∈ S2set, alphaS S * A S ^ 2) +
        2 * (∑ S ∈ S1set ∪ S2set, alphaS S * A S * B S) +
        (∑ S ∈ S1set ∪ S2set, alphaS S * B S ^ 2) := by
      have : ∀ S, alphaS S * (A S + B S) ^ 2 = alphaS S * A S ^ 2 + 2 * (alphaS S * A S * B S) + alphaS S * B S ^ 2 := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [Finset.sum_union hdisj12]
    have hpsd := fiveInv_psd (a0 := qA0) (b0 := qB0) (d1 := qD1) (eopp := qEopp) (eorth := qEorth) φ
      qFinal_ha0 qFinal_ht1u qFinal_heg qFinal_hdet
    rw [← qFinal_id φ] at hpsd
    have hS_sum' : ∑ S ∈ S1set ∪ S2set, (c0 / alphaS S) * ψS S ^ 2 -
        2 * c0 * (∑ S ∈ S1set ∪ S2set, ψS S * (A S + B S)) ≥
        -c0 * (∑ S ∈ S1set ∪ S2set, alphaS S * (A S + B S) ^ 2) := by
      have h1 : ∑ S ∈ S1set ∪ S2set, ((c0 / alphaS S) * ψS S ^ 2 - 2 * c0 * ψS S * (A S + B S)) =
          ∑ S ∈ S1set ∪ S2set, (c0 / alphaS S) * ψS S ^ 2 - 2 * c0 * ∑ S ∈ S1set ∪ S2set, ψS S * (A S + B S) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
        exact congrArg (fun x => ∑ S ∈ S1set ∪ S2set, (c0 / alphaS S) * ψS S ^ 2 - x)
          (Finset.sum_congr rfl fun _ _ => by ring)
      have h2 : ∑ S ∈ S1set ∪ S2set, (-c0 * alphaS S * (A S + B S) ^ 2) =
          -c0 * ∑ S ∈ S1set ∪ S2set, alphaS S * (A S + B S) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
      rw [h1, h2] at hS_sum; exact hS_sum
    have hdiff : rayleighForm ψ - lam * ∑ S : Truncation 2, ψ S ^ 2 ≥ 0 := by
      rw [rayleighForm_eq_kinetic_sub_annihilate, hRsplit, hkin_split, hψ_sq, hsec_eq1, hsec_eq2]
      have hR2 : ∑ R ∈ Rsector 2, annihilate ψ R ^ 2 = 7 * (∑ S ∈ S2set, ψS S ^ 2) - ∑ T ∈ Tsector 2, createHole 2 ψ T ^ 2 := by
        rw [hsec_eq2] at hcar; linarith
      rw [hR2, hR0_φ]
      have hc_pos : 0 < c0 / eps := div_pos (by norm_num [c0]) (by norm_num [eps])
      have hρ_scaled := mul_le_mul_of_nonneg_left hρ_bnd hc_pos.le
      rw [hfi_p] at hR1_exp
      rw [hfi_u] at hT2_sq
      rw [hfi_rho] at hρ_scaled
      have hpair_c := congrArg (2 * c0 * ·) hpair_id
      have hR1_c := congrArg (c0 * ·) hR1_exp
      have hAB_c := congrArg (c0 * ·) hAB_exp
      have hcross_c := congrArg (2 * c0 * ·) hcross
      simp only [lam, eps, c0] at hS_kin hS_sum' hψ0_sq hQ1 hη_sq hρ_scaled hpsd hT2_sq hpair_c hR1_c hAB_c hcross_c hfi_s1 hfi_s2 ⊢
      linarith [hS_kin, hS_sum', hψ0_sq, hQ1, hη_sq, hρ_scaled, hpsd, hpair_c, hR1_c, hT2_sq, hAB_c, hcross_c, hfi_s1, hfi_s2]
    rw [hnorm, mul_one] at hdiff; linarith
  · -- Upper bound witness: `w2 S := v2Fun S.val`
    let w2 : TrialVector 2 := fun S => v2Fun S.val
    have hN1 : ∑ S ∈ sector 2 1, w2 S ^ 2 = ∑ i : Fin 7, (FastM.s1SzM i.val : ℝ) * (FastM.v2S1M i.val : ℝ) ^ 2 := by
      rw [show (∑ S ∈ sector 2 1, w2 S ^ 2) = ∑ S ∈ S1set, v2Fun S ^ 2 from sum_sector_eq_set 2 1 (by omega) (fun X => v2Fun X ^ 2)]
      rw [s1_orbit_spec.1 (fun S => v2Fun S ^ 2) (fun g S _ => by
        rw [v2Fun_equiv, mul_pow, show (chi g * permSign g S) ^ 2 = 1 by rw [mul_pow, chi_sq, permSign_sq, one_mul], one_mul])]
      apply Finset.sum_congr rfl; intro i _; congr 1
      rw [v2Fun_of_s1 (s1_rep_mem i) (g0 := 0) (actS_one _), chi_one, permSign_one, one_mul, one_mul]
    have hN2 : ∑ S ∈ sector 2 2, w2 S ^ 2 = ∑ i : Fin 114, (FastM.s2SzM i.val : ℝ) * (FastM.v2S2M i.val : ℝ) ^ 2 := by
      rw [show (∑ S ∈ sector 2 2, w2 S ^ 2) = ∑ S ∈ S2set, v2Fun S ^ 2 from sum_sector_eq_set 2 2 le_rfl (fun X => v2Fun X ^ 2)]
      rw [s2_orbit_spec.1 (fun S => v2Fun S ^ 2) (fun g S _ => by
        rw [v2Fun_equiv, mul_pow, show (chi g * permSign g S) ^ 2 = 1 by rw [mul_pow, chi_sq, permSign_sq, one_mul], one_mul])]
      apply Finset.sum_congr rfl; intro i _; apply congrArg (fun x => (FastM.s2SzM i.val : ℝ) * x ^ 2)
      rw [v2Fun_of_s2 (s2_rep_mem i) (g0 := 0) (actS_one _), chi_one, permSign_one, one_mul, one_mul]
    have hKE1 : ∑ S ∈ sector 2 1, (kineticEnergy S.val : ℝ) * w2 S ^ 2 =
        ∑ i : Fin 7, (FastM.s1SzM i.val : ℝ) * (let (p, q) := FastM.s1GetM i.val; (FastM.kineticM (FastM.mkS1M p q) : ℝ)) * (FastM.v2S1M i.val : ℝ) ^ 2 := by
      rw [show (∑ S ∈ sector 2 1, (kineticEnergy S.val : ℝ) * w2 S ^ 2) = ∑ S ∈ S1set, (kineticEnergy S : ℝ) * v2Fun S ^ 2 from
        sum_sector_eq_set 2 1 (by omega) (fun X => (kineticEnergy X : ℝ) * v2Fun X ^ 2)]
      rw [s1_orbit_spec.1 (fun S => (kineticEnergy S : ℝ) * v2Fun S ^ 2) (fun g S _ => by
        rw [ohAct_kinetic, v2Fun_equiv, mul_pow, show (chi g * permSign g S) ^ 2 = 1 by rw [mul_pow, chi_sq, permSign_sq, one_mul], one_mul])]
      apply Finset.sum_congr rfl; intro i _
      rw [s1Rep_kinetic, v2Fun_of_s1 (s1_rep_mem i) (g0 := 0) (actS_one _), chi_one, permSign_one, one_mul]
      rcases FastM.s1GetM i.val with ⟨p, q⟩; push_cast; ring
    have hKE2 : ∑ S ∈ sector 2 2, (kineticEnergy S.val : ℝ) * w2 S ^ 2 =
        ∑ i : Fin 114, (FastM.s2SzM i.val : ℝ) * (let (p1, p2, q1, q2) := FastM.s2GetM i.val; (FastM.kineticM (FastM.mkS2M p1 p2 q1 q2) : ℝ)) * (FastM.v2S2M i.val : ℝ) ^ 2 := by
      rw [show (∑ S ∈ sector 2 2, (kineticEnergy S.val : ℝ) * w2 S ^ 2) = ∑ S ∈ S2set, (kineticEnergy S : ℝ) * v2Fun S ^ 2 from
        sum_sector_eq_set 2 2 le_rfl (fun X => (kineticEnergy X : ℝ) * v2Fun X ^ 2)]
      rw [s2_orbit_spec.1 (fun S => (kineticEnergy S : ℝ) * v2Fun S ^ 2) (fun g S _ => by
        rw [ohAct_kinetic, v2Fun_equiv, mul_pow, show (chi g * permSign g S) ^ 2 = 1 by rw [mul_pow, chi_sq, permSign_sq, one_mul], one_mul])]
      apply Finset.sum_congr rfl; intro i _
      rw [s2Rep_kinetic, v2Fun_of_s2 (s2_rep_mem i) (g0 := 0) (actS_one _), chi_one, permSign_one, one_mul]
      rcases FastM.s2GetM i.val with ⟨p1, p2, q1, q2⟩; push_cast; ring
    have hP0 : ∑ R ∈ Rsector 0, annihilate w2 R ^ 2 = ∑ i : Fin 2, (FastM.r0SzM i.val : ℝ) * (FastM.r0V2ValM i.val : ℝ) ^ 2 := by
      rw [r0_orbit_spec.1 (fun R => annihilate w2 R ^ 2) (fun g R _ => by
        rw [annihilate_equiv v2Fun v2Fun_equiv, mul_pow,
            show (chi g * permSign g R) ^ 2 = 1 by rw [mul_pow, chi_sq, permSign_sq, one_mul], one_mul])]
      apply Finset.sum_congr rfl; intro i _; rw [r0V2_of_rep i]
    have hP1 : ∑ R ∈ Rsector 1, annihilate w2 R ^ 2 = ∑ i : Fin 16, (FastM.r1SzM i.val : ℝ) * (FastM.r1V2ValM i.val : ℝ) ^ 2 := by
      rw [r1_orbit_spec.1 (fun R => annihilate w2 R ^ 2) (fun g R _ => by
        rw [annihilate_equiv v2Fun v2Fun_equiv, mul_pow,
            show (chi g * permSign g R) ^ 2 = 1 by rw [mul_pow, chi_sq, permSign_sq, one_mul], one_mul])]
      apply Finset.sum_congr rfl; intro i _; rw [r1V2_of_rep i]
    have hBy : ∑ T ∈ Tsector 2, createHole 2 w2 T ^ 2 = ∑ i : Fin 44, (FastM.t2SzM i.val : ℝ) * (FastM.t2V2ValM i.val : ℝ) ^ 2 := by
      rw [t2_orbit_spec.1 (fun T => createHole 2 w2 T ^ 2) (fun g T _ => by
        rw [createHole_equiv v2Fun v2Fun_equiv, mul_pow,
            show (chi g * permSign g T) ^ 2 = 1 by rw [mul_pow, chi_sq, permSign_sq, one_mul], one_mul])]
      apply Finset.sum_congr rfl; intro i _; rw [t2V2_of_rep i]
    have hvs := t_checkV2Sums; unfold FastM.checkV2Sums at hvs
    simp only [Bool.and_eq_true, intBeq_iff, intBle_iff] at hvs
    rcases hvs with ⟨⟨⟨⟨⟨⟨hN2eq, hKEeq⟩, hn2eq⟩, hp0eq⟩, hp1eq⟩, hbyeq⟩, hineq⟩
    have hnorm_val : ∑ S : Truncation 2, w2 S ^ 2 = (v2SumsN2 : ℝ) := by
      rw [sum_trunc2_eq, show w2 (mkS0T 2) = (FastM.v2S0M : ℝ) by simp [w2, v2Fun, mkS0T], hN1, hN2]
      have hcast : ∀ (n : ℕ) (f : ℕ → ℤ), ∑ i : Fin n, (f i.val : ℝ) = (((FastM.rangeM n).foldl (fun a i => a + f i) 0 : ℤ) : ℝ) := by
        intro n f; rw [foldl_sum_rangeM_int]; push_cast; rfl
      have h1 : ∑ i : Fin 7, (FastM.s1SzM i.val : ℝ) * (FastM.v2S1M i.val : ℝ) ^ 2 =
          (((FastM.rangeM 7).foldl (fun a i => a + (FastM.s1SzM i : ℤ) * FastM.v2S1M i * FastM.v2S1M i) 0 : ℤ) : ℝ) := by
        rw [foldl_sum_rangeM_int]; push_cast; apply Finset.sum_congr rfl; intro _ _; ring
      have h2 : ∑ i : Fin 114, (FastM.s2SzM i.val : ℝ) * (FastM.v2S2M i.val : ℝ) ^ 2 =
          (((FastM.rangeM 114).foldl (fun a i => a + (FastM.s2SzM i : ℤ) * FastM.v2S2M i * FastM.v2S2M i) 0 : ℤ) : ℝ) := by
        rw [foldl_sum_rangeM_int]; push_cast; apply Finset.sum_congr rfl; intro _ _; ring
      rw [h1, h2]; exact_mod_cast hN2eq
    apply rayleigh_of_unnorm w2 (-1788 / 1000)
    · rw [hnorm_val]; norm_num [v2SumsN2]
    · rw [hnorm_val, show (∑ T, ∑ S, w2 T * hamiltonian T.val S.val * w2 S) = rayleighForm w2 from rfl,
          rayleighForm_eq_kinetic_sub_annihilate]
      have hRsplit : ∑ R : Finset Mode, annihilate w2 R ^ 2 =
          (∑ R ∈ Rsector 0, annihilate w2 R ^ 2) + (∑ R ∈ Rsector 1, annihilate w2 R ^ 2) +
          (∑ R ∈ Rsector 2, annihilate w2 R ^ 2) := by
        have hsub : ∀ R : Finset Mode, R ∉ Rsector 0 ∪ Rsector 1 ∪ Rsector 2 → annihilate w2 R = 0 := by
          intro R hR; unfold annihilate
          apply Finset.sum_eq_zero; intro S _; apply Finset.sum_eq_zero; intro m hm
          split_ifs with he
          · exfalso; apply hR
            have hRc : R.card = 6 := by rw [← he, Finset.card_erase_of_mem hm, S.property.1, fermiSea_card]
            have hRle : (R \ fermiSea).card ≤ 2 :=
              (Finset.card_le_card (by rw [← he]; exact Finset.sdiff_subset_sdiff (Finset.erase_subset m S.val) le_rfl)).trans S.property.2
            simp only [Finset.mem_union, Rsector, Finset.mem_filter, Finset.mem_univ, true_and, hRc]; omega
          · rfl
        rw [← Finset.sum_subset (Finset.subset_univ (Rsector 0 ∪ Rsector 1 ∪ Rsector 2))]
        · rw [Finset.sum_union, Finset.sum_union]
          · rw [Finset.disjoint_left]; intro R h0 h1
            simp only [Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
          · rw [Finset.disjoint_left]; intro R h01 h2
            simp only [Finset.mem_union, Rsector, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2; omega
        · intro R _ hR; simp [hsub R hR]
      have hcar := car_hole_sector 2 w2
      rw [hRsplit, show ∑ R ∈ Rsector 2, annihilate w2 R ^ 2 = 7 * ∑ S ∈ sector 2 2, w2 S ^ 2 - ∑ T ∈ Tsector 2, createHole 2 w2 T ^ 2 by linarith]
      rw [sum_trunc2_eq, show (kineticEnergy (mkS0T 2).val : ℝ) = 0 by exact_mod_cast fermiSea_kinetic,
          zero_mul, zero_add, hKE1, hKE2, hN2, hP0, hP1, hBy]
      have hn2r : ∑ i : Fin 114, (FastM.s2SzM i.val : ℝ) * (FastM.v2S2M i.val : ℝ) ^ 2 = (v2SumsS2n : ℝ) := by
        have h : ∑ i : Fin 114, (FastM.s2SzM i.val : ℝ) * (FastM.v2S2M i.val : ℝ) ^ 2 =
            (((FastM.rangeM 114).foldl (fun a i => a + (FastM.s2SzM i : ℤ) * FastM.v2S2M i * FastM.v2S2M i) 0 : ℤ) : ℝ) := by
          rw [foldl_sum_rangeM_int]; push_cast; apply Finset.sum_congr rfl; intro _ _; ring
        rw [h]; exact_mod_cast hn2eq
      have hke_r : (∑ i : Fin 7, (FastM.s1SzM i.val : ℝ) * (let (p, q) := FastM.s1GetM i.val; (FastM.kineticM (FastM.mkS1M p q) : ℝ)) * (FastM.v2S1M i.val : ℝ) ^ 2) +
          (∑ i : Fin 114, (FastM.s2SzM i.val : ℝ) * (let (p1, p2, q1, q2) := FastM.s2GetM i.val; (FastM.kineticM (FastM.mkS2M p1 p2 q1 q2) : ℝ)) * (FastM.v2S2M i.val : ℝ) ^ 2) = (v2SumsKE : ℝ) := by
        have h1 : (∑ i : Fin 7, (FastM.s1SzM i.val : ℝ) * (let (p, q) := FastM.s1GetM i.val; (FastM.kineticM (FastM.mkS1M p q) : ℝ)) * (FastM.v2S1M i.val : ℝ) ^ 2) =
            (((FastM.rangeM 7).foldl (fun a i => let (p, q) := FastM.s1GetM i; a + ((FastM.s1SzM i * FastM.kineticM (FastM.mkS1M p q) : ℕ) : ℤ) * FastM.v2S1M i * FastM.v2S1M i) 0 : ℤ) : ℝ) := by
          rw [foldl_sum_rangeM_int]; push_cast; apply Finset.sum_congr rfl; intro i _; rcases FastM.s1GetM i.val with ⟨p, q⟩; push_cast; ring
        have h2 : (∑ i : Fin 114, (FastM.s2SzM i.val : ℝ) * (let (p1, p2, q1, q2) := FastM.s2GetM i.val; (FastM.kineticM (FastM.mkS2M p1 p2 q1 q2) : ℝ)) * (FastM.v2S2M i.val : ℝ) ^ 2) =
            (((FastM.rangeM 114).foldl (fun a i => let (p1, p2, q1, q2) := FastM.s2GetM i; a + ((FastM.s2SzM i * FastM.kineticM (FastM.mkS2M p1 p2 q1 q2) : ℕ) : ℤ) * FastM.v2S2M i * FastM.v2S2M i) 0 : ℤ) : ℝ) := by
          rw [foldl_sum_rangeM_int]; push_cast; apply Finset.sum_congr rfl; intro i _; rcases FastM.s2GetM i.val with ⟨p1, p2, q1, q2⟩; push_cast; ring
        rw [h1, h2]; exact_mod_cast hKEeq
      have hp0r : ∑ i : Fin 2, (FastM.r0SzM i.val : ℝ) * (FastM.r0V2ValM i.val : ℝ) ^ 2 = (v2SumsP0 : ℝ) := by
        have h : (∑ i : Fin 2, (FastM.r0SzM i.val : ℝ) * (FastM.r0V2ValM i.val : ℝ) ^ 2) =
            (((FastM.rangeM 2).foldl (fun a i => a + (FastM.r0SzM i : ℤ) * FastM.r0V2ValM i * FastM.r0V2ValM i) 0 : ℤ) : ℝ) := by
          rw [foldl_sum_rangeM_int]; push_cast; apply Finset.sum_congr rfl; intro _ _; ring
        rw [h]; exact_mod_cast hp0eq
      have hp1r : ∑ i : Fin 16, (FastM.r1SzM i.val : ℝ) * (FastM.r1V2ValM i.val : ℝ) ^ 2 = (v2SumsP1 : ℝ) := by
        have h : (∑ i : Fin 16, (FastM.r1SzM i.val : ℝ) * (FastM.r1V2ValM i.val : ℝ) ^ 2) =
            (((FastM.rangeM 16).foldl (fun a i => a + (FastM.r1SzM i : ℤ) * FastM.r1V2ValM i * FastM.r1V2ValM i) 0 : ℤ) : ℝ) := by
          rw [foldl_sum_rangeM_int]; push_cast; apply Finset.sum_congr rfl; intro _ _; ring
        rw [h]; exact_mod_cast hp1eq
      have hbyr : ∑ i : Fin 44, (FastM.t2SzM i.val : ℝ) * (FastM.t2V2ValM i.val : ℝ) ^ 2 = (v2SumsBy : ℝ) := by
        have h : (∑ i : Fin 44, (FastM.t2SzM i.val : ℝ) * (FastM.t2V2ValM i.val : ℝ) ^ 2) =
            (((FastM.rangeM 44).foldl (fun a i => a + (FastM.t2SzM i : ℤ) * FastM.t2V2ValM i * FastM.t2V2ValM i) 0 : ℤ) : ℝ) := by
          rw [foldl_sum_rangeM_int]; push_cast; apply Finset.sum_congr rfl; intro _ _; ring
        rw [h]; exact_mod_cast hbyeq
      have hin : (1000 : ℝ) * (22 * (v2SumsKE : ℝ) - 21 * (v2SumsS2n : ℝ) + 3 * ((v2SumsBy : ℝ) - (v2SumsP0 : ℝ) - (v2SumsP1 : ℝ))) ≤
          -1788 * (22 * (v2SumsN2 : ℝ)) := by exact_mod_cast hineq
      rw [hke_r, hn2r, hp0r, hp1r, hbyr]
      simp only [c0, v2SumsN2, v2SumsKE, v2SumsS2n, v2SumsP0, v2SumsP1, v2SumsBy] at hin ⊢
      norm_num at hin ⊢

end Sector2Rayleigh


end FermiPolaronProof

theorem one_two_pair_energy_gap :
    RayleighBounds 1 (-1775 / 1000) (-1773 / 1000) ∧
      RayleighBounds 2 (-1790 / 1000) (-1788 / 1000) ∧
      13 / 1000 ≤ truncationEnergy 1 - truncationEnergy 2 ∧
      truncationEnergy 1 - truncationEnergy 2 ≤ 17 / 1000 := by
  have h1 := FermiPolaronProof.rayleigh_bounds_1
  have h2 := FermiPolaronProof.rayleigh_bounds_2
  have hbnd : ∀ (n : ℕ) (lo hi : ℝ), RayleighBounds n lo hi →
      lo ≤ truncationEnergy n ∧ truncationEnergy n ≤ hi := fun n lo hi hb => by
    unfold truncationEnergy
    obtain ⟨ψ, hnorm, hup⟩ := hb.2
    have hne : {e : ℝ | ∃ ψ : TrialVector n, IsNormalized ψ ∧ rayleighForm ψ = e}.Nonempty :=
      ⟨rayleighForm ψ, ψ, hnorm, rfl⟩
    have hbb : BddBelow {e : ℝ | ∃ ψ : TrialVector n, IsNormalized ψ ∧ rayleighForm ψ = e} :=
      ⟨lo, by rintro e ⟨φ, hφ, rfl⟩; exact hb.1 φ hφ⟩
    exact ⟨le_csInf hne (by rintro e ⟨φ, hφ, rfl⟩; exact hb.1 φ hφ),
           (csInf_le hbb ⟨ψ, hnorm, rfl⟩).trans hup⟩
  obtain ⟨h1l, h1u⟩ := hbnd 1 (-1775 / 1000) (-1773 / 1000) h1
  obtain ⟨h2l, h2u⟩ := hbnd 2 (-1790 / 1000) (-1788 / 1000) h2
  exact ⟨h1, h2, by linarith, by linarith⟩

