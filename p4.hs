{-# LANGUAGE GADTs,FlexibleContexts #-}
{-# OPTIONS_GHC -Wno-missing-methods #-}

-- Abstract Syntax Definitions
data KULang where
  Num :: Int -> KULang
  Plus :: KULang -> KULang -> KULang
  Minus :: KULang -> KULang -> KULang
  Mult :: KULang -> KULang -> KULang
  Div :: KULang -> KULang -> KULang
  Exp :: KULang -> KULang -> KULang
  If0 :: KULang -> KULang -> KULang -> KULang
  Id :: String -> KULang
  Lambda :: String -> KULang -> KULang
  App :: KULang -> KULang -> KULang
  deriving (Show,Eq)

data KULangVal where
  NumV :: Int -> KULangVal
  ClosureV :: String -> KULang -> EnvVal -> KULangVal
  deriving (Show,Eq)

data KULangExt where
  NumX :: Int -> KULangExt
  PlusX :: KULangExt -> KULangExt -> KULangExt
  MinusX :: KULangExt -> KULangExt -> KULangExt
  MultX :: KULangExt -> KULangExt -> KULangExt
  DivX :: KULangExt -> KULangExt -> KULangExt
  ExpX :: KULangExt -> KULangExt -> KULangExt
  If0X :: KULangExt -> KULangExt -> KULangExt -> KULangExt
  LambdaX :: String -> KULangExt -> KULangExt
  AppX :: KULangExt -> KULangExt -> KULangExt
  BindX :: String -> KULangExt -> KULangExt -> KULangExt
  IdX :: String -> KULangExt
  deriving (Show,Eq)

-- Environment Definitions
type Env = [(String,KULang)]
type EnvVal = [(String,KULangVal)]

-- Reader Definition
data Reader e a = Reader (e -> Maybe a)

-- Monad Definition
instance Monad (Reader e) where
  g >>= f = Reader $ \e ->
    case runR g e of
      Nothing -> Nothing
      Just x -> runR (f x) e

-- Applicative Definition
instance Applicative (Reader e) where
  pure x = Reader $ \e -> Just x
  (Reader f) <*> (Reader g) = Reader $ \e ->
    case f e of
      Nothing -> Nothing
      Just fx ->
        case g e of
          Nothing -> Nothing
          Just gx -> Just (fx gx)

-- Functor Definition
instance Functor (Reader e) where
  fmap f (Reader g) = Reader $ \e ->
    case g e of
      Nothing -> Nothing
      Just x -> Just (f x)

-- Fail Definition
instance MonadFail (Reader e) where
  fail _ = Reader $ \_ -> Nothing

-- Helper Methods
runR :: Reader e a -> e -> Maybe a
runR (Reader f) e = f e

ask :: Reader a a
ask = Reader $ \e -> Just e

local :: (e->t) -> Reader t a -> Reader e a
local f r = Reader $ \e -> (runR r (f e))

useClosure :: String -> KULangVal -> EnvVal -> EnvVal -> EnvVal
useClosure i v e _ = (i,v):e

lookupEnv :: String -> Env -> Maybe KULang
lookupEnv _ [] = Nothing
lookupEnv x ((y,v):ys)
  | x == y = Just v
  | otherwise = lookupEnv x ys

lookupEnvVal :: String -> EnvVal -> Maybe KULangVal
lookupEnvVal _ [] = Nothing
lookupEnvVal x ((y,v):ys)
  | x == y = Just v
  | otherwise = lookupEnvVal x ys

getNum :: KULang -> Maybe Int
getNum (Num n) = Just n
getNum _ = Nothing

getNumV :: KULangVal -> Maybe Int
getNumV (NumV n) = Just n
getNumV _ = Nothing

-----------------------------
----- Project Exercises -----
-----------------------------

-- Part 1: Scoping

-- Exercise 1:
evalDyn :: Env -> KULang -> (Maybe KULang)
evalDyn _ (Num n) = Just (Num n)

evalDyn env (Plus x y) = do
  vx <- evalDyn env x
  vy <- evalDyn env y
  nx <- getNum vx
  ny <- getNum vy
  Just (Num (nx + ny))

evalDyn env (Minus x y) = do
  vx <- evalDyn env x
  vy <- evalDyn env y
  nx <- getNum vx
  ny <- getNum vy
  Just (Num (nx - ny))

evalDyn env (Mult x y) = do
  vx <- evalDyn env x
  vy <- evalDyn env y
  nx <- getNum vx
  ny <- getNum vy
  Just (Num (nx * ny))

evalDyn env (Div x y) = do
  vx <- evalDyn env x
  vy <- evalDyn env y
  nx <- getNum vx
  ny <- getNum vy
  if ny == 0
    then Nothing
    else Just (Num (nx `div` ny))

evalDyn env (Exp x y) = do
  vx <- evalDyn env x
  vy <- evalDyn env y
  nx <- getNum vx
  ny <- getNum vy
  if ny < 0
    then Nothing
    else Just (Num (nx ^ ny))

evalDyn env (If0 c t e) = do
  vc <- evalDyn env c
  nc <- getNum vc
  if nc == 0
    then evalDyn env t
    else evalDyn env e

evalDyn env (Id x) = lookupEnv x env

evalDyn _ (Lambda x b) = Just (Lambda x b)

evalDyn env (App f a) = do
  vf <- evalDyn env f
  va <- evalDyn env a
  case vf of
    Lambda x b -> evalDyn ((x,va):env) b
    _ -> Nothing

-- Exercise 2:
evalStat :: EnvVal -> KULang -> (Maybe KULangVal)
evalStat _ (Num n) = Just (NumV n)

evalStat env (Plus x y) = do
  vx <- evalStat env x
  vy <- evalStat env y
  nx <- getNumV vx
  ny <- getNumV vy
  Just (NumV (nx + ny))

evalStat env (Minus x y) = do
  vx <- evalStat env x
  vy <- evalStat env y
  nx <- getNumV vx
  ny <- getNumV vy
  Just (NumV (nx - ny))

evalStat env (Mult x y) = do
  vx <- evalStat env x
  vy <- evalStat env y
  nx <- getNumV vx
  ny <- getNumV vy
  Just (NumV (nx * ny))

evalStat env (Div x y) = do
  vx <- evalStat env x
  vy <- evalStat env y
  nx <- getNumV vx
  ny <- getNumV vy
  if ny == 0
    then Nothing
    else Just (NumV (nx `div` ny))

evalStat env (Exp x y) = do
  vx <- evalStat env x
  vy <- evalStat env y
  nx <- getNumV vx
  ny <- getNumV vy
  if ny < 0
    then Nothing
    else Just (NumV (nx ^ ny))

evalStat env (If0 c t e) = do
  vc <- evalStat env c
  nc <- getNumV vc
  if nc == 0
    then evalStat env t
    else evalStat env e

evalStat env (Id x) = lookupEnvVal x env

evalStat env (Lambda x b) = Just (ClosureV x b env)

evalStat env (App f a) = do
  vf <- evalStat env f
  va <- evalStat env a
  case vf of
    ClosureV x b cloEnv -> evalStat ((x,va):cloEnv) b
    _ -> Nothing

-- Part 2: Elaboration

-- Exercise 3:
elabTerm :: KULangExt -> KULang
elabTerm (NumX n) = Num n
elabTerm (PlusX x y) = Plus (elabTerm x) (elabTerm y)
elabTerm (MinusX x y) = Minus (elabTerm x) (elabTerm y)
elabTerm (MultX x y) = Mult (elabTerm x) (elabTerm y)
elabTerm (DivX x y) = Div (elabTerm x) (elabTerm y)
elabTerm (ExpX x y) = Exp (elabTerm x) (elabTerm y)
elabTerm (If0X c t e) = If0 (elabTerm c) (elabTerm t) (elabTerm e)
elabTerm (LambdaX x b) = Lambda x (elabTerm b)
elabTerm (AppX f a) = App (elabTerm f) (elabTerm a)
elabTerm (BindX x v b) = App (Lambda x (elabTerm b)) (elabTerm v)
elabTerm (IdX x) = Id x

-- Exercise 4:
interpElab :: EnvVal -> KULangExt -> (Maybe KULangVal)
interpElab env a = evalStat env (elabTerm a)

-- Part 3: Reader Monad

-- Exercise 5:
evalReader :: KULang -> Reader EnvVal KULangVal
evalReader (Num n) = pure (NumV n)

evalReader (Plus x y) = do
  vx <- evalReader x
  vy <- evalReader y
  nx <- case vx of
    NumV n -> pure n
    _ -> fail ""
  ny <- case vy of
    NumV n -> pure n
    _ -> fail ""
  pure (NumV (nx + ny))

evalReader (Minus x y) = do
  vx <- evalReader x
  vy <- evalReader y
  nx <- case vx of
    NumV n -> pure n
    _ -> fail ""
  ny <- case vy of
    NumV n -> pure n
    _ -> fail ""
  pure (NumV (nx - ny))

evalReader (Mult x y) = do
  vx <- evalReader x
  vy <- evalReader y
  nx <- case vx of
    NumV n -> pure n
    _ -> fail ""
  ny <- case vy of
    NumV n -> pure n
    _ -> fail ""
  pure (NumV (nx * ny))

evalReader (Div x y) = do
  vx <- evalReader x
  vy <- evalReader y
  nx <- case vx of
    NumV n -> pure n
    _ -> fail ""
  ny <- case vy of
    NumV n -> pure n
    _ -> fail ""
  if ny == 0
    then fail ""
    else pure (NumV (nx `div` ny))

evalReader (Exp x y) = do
  vx <- evalReader x
  vy <- evalReader y
  nx <- case vx of
    NumV n -> pure n
    _ -> fail ""
  ny <- case vy of
    NumV n -> pure n
    _ -> fail ""
  if ny < 0
    then fail ""
    else pure (NumV (nx ^ ny))

evalReader (If0 c t e) = do
  vc <- evalReader c
  nc <- case vc of
    NumV n -> pure n
    _ -> fail ""
  if nc == 0
    then evalReader t
    else evalReader e

evalReader (Id x) = do
  env <- ask
  case lookupEnvVal x env of
    Just v -> pure v
    Nothing -> fail ""

evalReader (Lambda x b) = do
  env <- ask
  pure (ClosureV x b env)

evalReader (App f a) = do
  vf <- evalReader f
  va <- evalReader a
  case vf of
    ClosureV x b cloEnv -> local (useClosure x va cloEnv) (evalReader b)
    _ -> fail ""

-- Exercise 6:
interpReader :: KULangExt -> Maybe KULangVal
interpReader a = runR (evalReader (elabTerm a)) []